/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import CRRAOverlapSaving
import HouseholdPlan
import WorkerSaving

/-!
# Lifecycle household economy (Stage 1372)

Roadmap 1367--1416, Milestone 12 (complete human economy),
Stage 1372: consumption, saving, labour and ownership across
the human lifecycle. The landed base has the pieces in
separate places: workers' saving along a wage path
(`WorkerSaving.saves_iff`, `WorkerSaving.borrowing_needed`),
the CRRA saving rate (`CRRAOverlapSaving.srate`,
`CRRAOverlapSaving.saving_closed`), optimal hours at a date
(`HouseholdPlan.lopt_intra`, `LabourAllTypes.lopt_mem`), and
household income split between wages and ownership
(`AutomationOwnership.income`). No landed stage assembles
them into one age-indexed household that is young, then at
peak earnings, then retired, and asks what its wealth and
ownership do over that life. This stage does that assembly
in a three-age lifecycle (young, peak, retired) with general
age-indexed wealth and ownership-share paths underneath, and
states exactly where the assembly stops.

A `LifecycleHousehold` earns `youngWage * youngHours` when
young and `peakWage * peakHours` at peak, receives `pension`
in retirement with no labour income, and at every age
receives an ownership dividend
`(1 - wageShare) * ownershipShare * revenue`: the owners'
share of revenue times its ownership share, the ownership
channel of the landed income split. Wealth carried between
ages earns the gross return `grossReturn` (`1` is
interest-free storage; the dividend, not interest, is the
return to ownership here). `discount` and `leisureWeight`
are the household's patience and leisure weight, entering
the cited saving and hours rules. `consumptionFloor` is a
minimum acceptable consumption, `initialWealth` is wealth
at the start of youth, and `capitalValue` is the value of
the productive capital against which ownership shares are
measured.

**Results.**

* `income_decomposition`: income at each age is labour
  income (young, peak, then exactly zero in retirement)
  plus pension in retirement plus the ownership dividend
  at every age. An assetless household (`ownershipShare =
  0`) receives no dividend at any age, and peak income
  exceeds young income exactly when peak labour income
  exceeds young labour income, the dividend cancelling.
* `budget_identity`: the wealth path obeys
  `wealth (t + 1) = grossReturn * (wealth t + income t -
  consumption t)` at every age, saving is resources less
  consumption, and next wealth is nonnegative exactly when
  consumption does not exceed resources (positive gross
  return). The three-age unrolling is exact.
* `wealth_hump`: the lifecycle wealth hump is derived, not
  assumed. With gross return at least one, positive saving
  when young and at peak, wealth strictly rises into peak
  age and again into retirement; with retirement
  consumption above pension, dividend and the return on
  accumulated wealth, wealth then strictly falls. Wealth
  peaks at retirement exactly under those stated
  conditions, and not in general (see the NEGATIVEs).
* `retirement_adequacy`: retirement consumption at the
  floor is feasible without ending in debt exactly when
  the floor does not exceed retirement resources
  (accumulated wealth plus pension plus dividend). The
  adequacy condition is an exact inequality in the
  quantities the household actually accumulated.
* `ownership_accumulation`: the ownership-share path
  telescopes exactly: the share after `n` ages is the
  initial share plus cumulative net saving (income less
  consumption) over capital value. The share rises at an
  age exactly when net saving at that age is positive
  (positive capital value), and reaching a target share
  is exactly a cumulative-saving requirement.
* `consumption_smoothing`: at gross return one, constant
  consumption equal to lifetime resources over three ages
  exactly exhausts the budget over the lifecycle, ending
  at zero wealth. Smoothing is a lifetime-resources
  statement; whether it is feasible age by age under a
  no-borrowing constraint is a separate question, answered
  negatively below when young resources fall short.
* `labour_lifecycle`: with hours in `[0, 1)`, labour
  income at each working age is nonnegative and below the
  full-time wage, retirement labour income is zero, and
  the pension replacement rate is pension over peak labour
  income, below one exactly when the pension is below
  peak labour income. The landed optimal-hours rule that
  would choose the hours is cited whole in
  `cited_household_legs`.
* `dividend_sustains_retirement`: ownership income can
  carry retirement. Retirement income reaches the
  consumption floor exactly when the dividend covers the
  gap between floor and pension, and a sufficient
  ownership share is computed exactly: at positive owners'
  revenue share, `ownershipShare` at least
  `(consumptionFloor - pension) /
  ((1 - wageShare) * revenue)` suffices and is necessary.
  A wage-only household has no such channel.
* `cited_household_legs`: the landed legs, whole.
  Workers' saving: a worker holding only the wage saves
  exactly when `β * w > (1 - β) * H`, borrows when the
  inequality reverses, and at constant wage and return
  saves exactly when `β * R > 1`. CRRA saving: the saving
  rate in closed form, its log limit `β / (1 + β)`, and
  its response to the return signed by risk aversion.
  Hours: optimal hours meet the intratemporal condition
  and lie in `[0, 1)`. Incidence: household incomes sum
  to revenue, an assetless household receives only its
  wage channel, and an ownership floor guarantees an
  income floor. Cited as proved there, not re-derived.
* `dilution_NEGATIVE` (NEGATIVE): positive lifecycle
  saving does not guarantee ownership accumulation. If
  capital value grows by `growth` while the household
  saves, its share moves to
  `(ownershipShare * capitalValue + saving) /
  (capitalValue + growth)`, which is strictly below the
  initial share exactly when saving is below
  `ownershipShare * growth` -- including at strictly
  positive saving. Saving is not ownership accumulation
  when the capital stock grows faster than the saving.
* `borrowing_constraint_NEGATIVE` (NEGATIVE): consumption
  smoothing need not be feasible. When smoothed
  consumption exceeds young resources, every no-borrowing
  young consumption falls strictly short of the smoothed
  level, even though lifetime resources exactly fund it.
  The young household is liquidity constrained by the
  timing of its own lifecycle income, not by lifetime
  poverty. The same statement holds for any consumption
  floor above young resources.
* `retirement_shortfall_NEGATIVE` (NEGATIVE): a lifecycle
  of positive saving need not fund retirement at the
  floor. If the floor exceeds retirement resources, every
  consumption at or above the floor ends retirement in
  strict debt and every debt-free consumption falls
  strictly below the floor. Adequacy is decided by the
  accumulated quantities, not by the fact of having saved.
* `witness_concrete`: non-vacuity at numbers. Young wage
  `4` at hours `1 / 2`, peak wage `6` at hours `3 / 4`,
  pension `1`, gross return `1`, ownership share `1 / 4`,
  revenue `8`, wage share `1 / 2`, floor `13 / 4`, initial
  wealth `0`, capital value `10`: dividend `1`, incomes
  `3`, `11 / 2`, `2`, lifetime resources `21 / 2`,
  smoothed consumption `7 / 2` against young resources
  `3`, wealth path `0`, `1`, `5 / 2`, `0` at consumption
  `2`, `4`, `9 / 2` -- the hump, peaking at retirement --
  ownership share rising to `7 / 20` after young saving
  of `1`, replacement rate `2 / 9`, retirement resources
  `9 / 2` clearing the floor `13 / 4` but not a floor
  of `5`, pension plus dividend `2` below the floor with
  accumulated wealth covering the gap,
  and dilution: saving `1` against capital growth `10`
  moves the share from `1 / 4` down to `7 / 40`.

**Supplied:** the wage and hours profile, pension, gross
return, discount and leisure weights, ownership share,
revenue and wage share, consumption floor, initial wealth,
capital value, the three-age timing, and the consumption
path wherever a path is evaluated.
**Derived:** age-by-age income decomposition, budget
identities and the three-age unrolling, the wealth hump
under stated saving and dissaving conditions, the exact
retirement-adequacy inequality, ownership-share
telescoping and target-share requirements, the smoothing
budget at gross return one, replacement-rate accounting,
the ownership share sufficient for retirement at the
floor, and all three NEGATIVEs.

**Built on.** `WorkerSaving` (`saves_iff`,
`borrowing_needed`, `constant_saves_iff`: when a worker
saves, borrows, and the constant-path threshold),
`CRRAOverlapSaving` (`kap`, `srate`, `saving_closed`,
`srate_log`, `srate_strictMono`, `srate_strictAnti`: the
CRRA saving rate and its return response),
`HouseholdPlan` (`Intra`, `lopt_intra`: the intratemporal
hours condition), `LabourAllTypes` (`lopt`, `lopt_mem`:
optimal hours in `[0, 1)`), `AutomationOwnership`
(`income`, `income_total`, `assetless_income`,
`income_floor`: the wage/ownership income split). Every
cited statement is used as proved there, not re-derived.

**Status: PARTIAL.** The three-age lifecycle accounting is
complete as stated: one household, supplied wage/hours/
pension profile, supplied consumption path evaluated
against exact budget, hump, adequacy and ownership
conditions. Not yet joined: consumption and hours chosen
by optimisation inside this lifecycle (the landed saving
and hours rules are cited, not yet solved jointly over
the three ages), many overlapping cohorts whose saving
funds the capital value and revenue taken as given here,
mortality and uncertain lifespan, bequests, household
formation and children, health and care costs in old age,
and any equilibrium wage, pension or revenue determination.

**Not claimed.** No claim that three ages describe a real
lifespan, that the supplied profile matches any real
earnings path, that smoothing is optimal here (it is
budget-exact, and separately shown sometimes infeasible),
that pensions or dividends will in fact cover any floor,
or any number about a real household's wealth, saving or
retirement.
-/

namespace LifecycleHouseholdEconomy

open scoped BigOperators

/-- A lifecycle household: young and peak wages and hours,
retirement `pension`, gross return on carried wealth,
`discount` and `leisureWeight` for the cited saving and
hours rules, `ownershipShare` of productive capital,
`revenue` and `wageShare` splitting revenue between wages
and owners, a `consumptionFloor`, `initialWealth` at the
start of youth, and `capitalValue`, the value of capital
against which ownership shares are measured. Each field on
its own line with its own type. -/
structure LifecycleHousehold where
  youngWage : ℝ
  youngHours : ℝ
  peakWage : ℝ
  peakHours : ℝ
  pension : ℝ
  grossReturn : ℝ
  discount : ℝ
  leisureWeight : ℝ
  ownershipShare : ℝ
  revenue : ℝ
  wageShare : ℝ
  consumptionFloor : ℝ
  initialWealth : ℝ
  capitalValue : ℝ

#print axioms LifecycleHouseholdEconomy.LifecycleHousehold

/-- The ownership dividend at every age: the owners' share
of revenue times the household's ownership share. -/
def dividend (e : LifecycleHousehold) : ℝ :=
  (1 - e.wageShare) * e.ownershipShare * e.revenue

#print axioms LifecycleHouseholdEconomy.dividend

/-- Labour income by age: young wage times young hours at
age `0`, peak wage times peak hours at age `1`, and zero
from retirement (age `2`) on. -/
def labourIncome (e : LifecycleHousehold) (t : ℕ) : ℝ :=
  if t = 0 then e.youngWage * e.youngHours
  else if t = 1 then e.peakWage * e.peakHours
  else 0

#print axioms LifecycleHouseholdEconomy.labourIncome

/-- Pension income by age: zero while working, the pension
from retirement on. -/
def pensionIncome (e : LifecycleHousehold) (t : ℕ) : ℝ :=
  if t = 0 then 0
  else if t = 1 then 0
  else e.pension

#print axioms LifecycleHouseholdEconomy.pensionIncome

/-- Total income at age `t`: labour income plus pension
income plus the ownership dividend. -/
def incomeAt (e : LifecycleHousehold) (t : ℕ) : ℝ :=
  labourIncome e t + pensionIncome e t + dividend e

#print axioms LifecycleHouseholdEconomy.incomeAt

/-- The wealth path under a consumption path `c`: initial
wealth at age `0`, and each age wealth plus income less
consumption carried at the gross return. -/
def wealthPath (e : LifecycleHousehold) (c : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => e.initialWealth
  | t + 1 => e.grossReturn
      * (wealthPath e c t + incomeAt e t - c t)

#print axioms LifecycleHouseholdEconomy.wealthPath

/-- Saving at age `t` under consumption path `c`: resources
(wealth plus income) less consumption, the amount carried
into the next age before the gross return. -/
def savingAt (e : LifecycleHousehold) (c : ℕ → ℝ)
    (t : ℕ) : ℝ :=
  wealthPath e c t + incomeAt e t - c t

#print axioms LifecycleHouseholdEconomy.savingAt

/-- Net saving at age `t`: income less consumption, the
flow that buys ownership share. -/
def netSavingAt (e : LifecycleHousehold) (c : ℕ → ℝ)
    (t : ℕ) : ℝ :=
  incomeAt e t - c t

#print axioms LifecycleHouseholdEconomy.netSavingAt

/-- The ownership-share path under consumption path `c`:
the initial share, rising each age by net saving over
capital value. -/
noncomputable def sharePath (e : LifecycleHousehold) (c : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => e.ownershipShare
  | t + 1 => sharePath e c t
      + netSavingAt e c t / e.capitalValue

#print axioms LifecycleHouseholdEconomy.sharePath

/-- Lifetime resources over the three ages: initial wealth
plus young, peak and retirement income. -/
def lifetimeResources (e : LifecycleHousehold) : ℝ :=
  e.initialWealth + incomeAt e 0 + incomeAt e 1
    + incomeAt e 2

#print axioms LifecycleHouseholdEconomy.lifetimeResources

/-- Smoothed consumption: lifetime resources spread evenly
over the three ages. -/
noncomputable def smoothedConsumption (e : LifecycleHousehold) : ℝ :=
  lifetimeResources e / 3

#print axioms LifecycleHouseholdEconomy.smoothedConsumption

/-- The pension replacement rate: pension over peak labour
income. -/
noncomputable def replacementRate (e : LifecycleHousehold) : ℝ :=
  e.pension / (e.peakWage * e.peakHours)

#print axioms LifecycleHouseholdEconomy.replacementRate

/-- The ownership share after saving `saving` while capital
value grows by `growth`: holdings plus saving over the
grown capital value. -/
noncomputable def dilutedShare (e : LifecycleHousehold) (saving : ℝ)
    (growth : ℝ) : ℝ :=
  (e.ownershipShare * e.capitalValue + saving)
    / (e.capitalValue + growth)

#print axioms LifecycleHouseholdEconomy.dilutedShare

/-- Retirement resources under consumption path `c`: wealth
accumulated into retirement plus pension plus dividend,
the most retirement consumption can be without ending in
debt. -/
def retirementResources (e : LifecycleHousehold)
    (c : ℕ → ℝ) : ℝ :=
  wealthPath e c 2 + incomeAt e 2

#print axioms LifecycleHouseholdEconomy.retirementResources

/-- **Income across the lifecycle.** Young income is young
labour income plus the dividend, peak income is peak labour
income plus the dividend, retirement income is pension plus
dividend with labour income exactly zero, an assetless
household receives no dividend, and peak income exceeds
young income exactly when peak labour income exceeds young
labour income: the dividend, received at every age, cancels
from the age profile. -/
theorem income_decomposition {e : LifecycleHousehold} :
    incomeAt e 0
        = e.youngWage * e.youngHours + dividend e ∧
    incomeAt e 1
        = e.peakWage * e.peakHours + dividend e ∧
    incomeAt e 2 = e.pension + dividend e ∧
    labourIncome e 2 = 0 ∧
    (e.ownershipShare = 0 → dividend e = 0) ∧
    (incomeAt e 0 < incomeAt e 1
      ↔ e.youngWage * e.youngHours
        < e.peakWage * e.peakHours) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · unfold incomeAt labourIncome pensionIncome
    norm_num
  · unfold incomeAt labourIncome pensionIncome
    norm_num
  · unfold incomeAt labourIncome pensionIncome
    norm_num
  · intro hθ
    unfold dividend
    rw [hθ]
    ring
  · have h0 : incomeAt e 0
        = e.youngWage * e.youngHours + dividend e := by
      unfold incomeAt labourIncome pensionIncome
      norm_num
    have h1 : incomeAt e 1
        = e.peakWage * e.peakHours + dividend e := by
      unfold incomeAt labourIncome pensionIncome
      norm_num
    rw [h0, h1]
    constructor <;> intro h <;> linarith

#print axioms LifecycleHouseholdEconomy.income_decomposition

/-- **Budget identities.** Wealth next age is the gross
return times saving, saving is resources less consumption,
next wealth is nonnegative exactly when consumption does
not exceed resources (positive gross return), consuming
exactly resources carries zero wealth forward, and the
three-age unrolling of terminal wealth is exact. -/
theorem budget_identity {e : LifecycleHousehold}
    {c : ℕ → ℝ} (hR : 0 < e.grossReturn) :
    (∀ t : ℕ, wealthPath e c (t + 1)
      = e.grossReturn * savingAt e c t) ∧
    (∀ t : ℕ, savingAt e c t
      = wealthPath e c t + incomeAt e t - c t) ∧
    (∀ t : ℕ, 0 ≤ wealthPath e c (t + 1)
      ↔ c t ≤ wealthPath e c t + incomeAt e t) ∧
    (∀ t : ℕ, c t = wealthPath e c t + incomeAt e t →
      wealthPath e c (t + 1) = 0) ∧
    wealthPath e c 3
      = e.grossReturn * (e.grossReturn
          * (e.grossReturn
            * (e.initialWealth + incomeAt e 0 - c 0)
            + incomeAt e 1 - c 1)
          + incomeAt e 2 - c 2) := by
  refine ⟨fun t : ℕ => rfl, fun t : ℕ => rfl, ?_, ?_, rfl⟩
  · intro t
    show 0 ≤ e.grossReturn
        * (wealthPath e c t + incomeAt e t - c t) ↔ _
    constructor
    · intro h
      have hnn : 0 ≤ wealthPath e c t + incomeAt e t
          - c t :=
        nonneg_of_mul_nonneg_right h hR
      linarith
    · intro h
      exact mul_nonneg hR.le (by linarith)
  · intro t ht
    show e.grossReturn
        * (wealthPath e c t + incomeAt e t - c t) = 0
    rw [ht]
    ring

#print axioms LifecycleHouseholdEconomy.budget_identity

/-- **The lifecycle wealth hump, derived.** With gross
return at least one, nonnegative initial wealth, and
positive net saving (income above consumption) when young
and at peak, wealth strictly
rises into peak age and again into retirement. If
retirement consumption exceeds retirement income plus the
return-adjusted draw on accumulated wealth
(`wealth 2 - wealth 2 / grossReturn`), wealth then strictly
falls. The peak of wealth at retirement is a consequence
of the saving pattern, not an assumption about age. -/
theorem wealth_hump {e : LifecycleHousehold} {c : ℕ → ℝ}
    (hR : 1 ≤ e.grossReturn) (ha0 : 0 ≤ e.initialWealth)
    (hs0 : 0 < netSavingAt e c 0) (hs1 : 0 < netSavingAt e c 1)
    (hdissave : incomeAt e 2
      + (wealthPath e c 2
        - wealthPath e c 2 / e.grossReturn) < c 2) :
    wealthPath e c 0 < wealthPath e c 1 ∧
    wealthPath e c 1 < wealthPath e c 2 ∧
    wealthPath e c 3 < wealthPath e c 2 := by
  have hRpos : 0 < e.grossReturn := by linarith
  have hw1 : wealthPath e c 1
      = e.grossReturn * savingAt e c 0 := rfl
  have hw2 : wealthPath e c 2
      = e.grossReturn * savingAt e c 1 := rfl
  have hs0' : savingAt e c 0
      = e.initialWealth + netSavingAt e c 0 := by
    unfold savingAt netSavingAt
    show e.initialWealth + incomeAt e 0 - c 0 = _
    ring
  have hs1' : savingAt e c 1
      = wealthPath e c 1 + netSavingAt e c 1 := by
    unfold savingAt netSavingAt
    ring
  have ha1 : 0 ≤ wealthPath e c 1 := by
    rw [hw1, hs0']
    exact mul_nonneg hRpos.le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · show e.initialWealth < wealthPath e c 1
    rw [hw1, hs0']
    nlinarith [mul_le_mul_of_nonneg_right hR
      (show (0 : ℝ) ≤ e.initialWealth
        + netSavingAt e c 0 by linarith), hs0, ha0]
  · rw [hw2, hs1']
    nlinarith [mul_le_mul_of_nonneg_right hR
      (show (0 : ℝ) ≤ wealthPath e c 1
        + netSavingAt e c 1 by linarith), hs1, ha1]
  · show e.grossReturn
        * (wealthPath e c 2 + incomeAt e 2 - c 2)
      < wealthPath e c 2
    have hlt : wealthPath e c 2 + incomeAt e 2 - c 2
        < wealthPath e c 2 / e.grossReturn := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt hRpos
    rwa [mul_div_cancel₀ _ hRpos.ne'] at hmul

#print axioms LifecycleHouseholdEconomy.wealth_hump

/-- **Retirement adequacy is an exact inequality.**
Retirement consumption at the floor ends retirement
debt-free exactly when the floor does not exceed
retirement resources, and retirement resources are
accumulated wealth plus pension plus dividend. What the
household saved, what the pension pays and what ownership
yields are the three and only three terms. -/
theorem retirement_adequacy {e : LifecycleHousehold}
    {c : ℕ → ℝ} (hR : 0 < e.grossReturn)
    (hc2 : c 2 = e.consumptionFloor) :
    (0 ≤ wealthPath e c 3
      ↔ e.consumptionFloor ≤ retirementResources e c) ∧
    retirementResources e c
      = wealthPath e c 2 + e.pension + dividend e := by
  constructor
  · show 0 ≤ e.grossReturn
        * (wealthPath e c 2 + incomeAt e 2 - c 2) ↔ _
    unfold retirementResources
    constructor
    · intro h
      have hnn : 0 ≤ wealthPath e c 2 + incomeAt e 2
          - c 2 :=
        nonneg_of_mul_nonneg_right h hR
      rw [hc2] at hnn
      linarith
    · intro h
      exact mul_nonneg hR.le (by linarith)
  · unfold retirementResources incomeAt labourIncome
      pensionIncome
    norm_num
    ring

#print axioms LifecycleHouseholdEconomy.retirement_adequacy

/-- **Ownership accumulation telescopes.** The share after
`n` ages is the initial share plus cumulative net saving
over capital value; the share rises at an age exactly when
net saving there is positive; and reaching a target share
by age `n` is exactly the cumulative-saving requirement
`(target - ownershipShare) * capitalValue` (positive
capital value). Ownership over the lifecycle is cumulative
net saving measured against the capital stock, nothing
else. -/
theorem ownership_accumulation {e : LifecycleHousehold}
    {c : ℕ → ℝ} (hK : 0 < e.capitalValue) :
    (∀ n : ℕ, sharePath e c n
      = e.ownershipShare
        + (∑ t ∈ Finset.range n, netSavingAt e c t)
          / e.capitalValue) ∧
    (∀ t : ℕ, sharePath e c t < sharePath e c (t + 1)
      ↔ 0 < netSavingAt e c t) ∧
    (∀ (n : ℕ) (target : ℝ), target ≤ sharePath e c n
      ↔ (target - e.ownershipShare) * e.capitalValue
        ≤ ∑ t ∈ Finset.range n, netSavingAt e c t) := by
  have htele : ∀ n : ℕ, sharePath e c n
      = e.ownershipShare
        + (∑ t ∈ Finset.range n, netSavingAt e c t)
          / e.capitalValue := by
    intro n
    induction n with
    | zero =>
      simp [sharePath]
    | succ k ih =>
      show sharePath e c k
          + netSavingAt e c k / e.capitalValue = _
      rw [ih, Finset.sum_range_succ, add_div]
      ring
  refine ⟨htele, ?_, ?_⟩
  · intro t
    show sharePath e c t
        < sharePath e c t
          + netSavingAt e c t / e.capitalValue ↔ _
    constructor
    · intro h
      have hdiv : 0 < netSavingAt e c t
          / e.capitalValue := by linarith
      exact (div_pos_iff_of_pos_right hK).mp hdiv
    · intro h
      have hdiv : 0 < netSavingAt e c t
          / e.capitalValue := div_pos h hK
      linarith
  · intro n target
    rw [htele n]
    constructor
    · intro h
      have hdiv : target - e.ownershipShare
          ≤ (∑ t ∈ Finset.range n, netSavingAt e c t)
            / e.capitalValue := by linarith
      exact (le_div_iff₀ hK).mp hdiv
    · intro h
      have hdiv : target - e.ownershipShare
          ≤ (∑ t ∈ Finset.range n, netSavingAt e c t)
            / e.capitalValue :=
        (le_div_iff₀ hK).mpr h
      linarith

#print axioms LifecycleHouseholdEconomy.ownership_accumulation

/-- **Consumption smoothing exhausts lifetime resources.**
At gross return one, consuming the smoothed level at every
age ends the lifecycle at exactly zero wealth, total
consumption over the three ages is lifetime resources, and
smoothed consumption is positive exactly when lifetime
resources are. Smoothing is budget-exact over the life;
its age-by-age feasibility is the separate question of
`borrowing_constraint_NEGATIVE`. -/
theorem consumption_smoothing {e : LifecycleHousehold}
    (hR : e.grossReturn = 1) :
    wealthPath e (fun _t : ℕ => smoothedConsumption e) 3
        = 0 ∧
    3 * smoothedConsumption e = lifetimeResources e ∧
    (0 < smoothedConsumption e
      ↔ 0 < lifetimeResources e) := by
  refine ⟨?_, ?_, ?_⟩
  · show e.grossReturn * (e.grossReturn
        * (e.grossReturn
          * (e.initialWealth + incomeAt e 0
            - smoothedConsumption e)
          + incomeAt e 1 - smoothedConsumption e)
        + incomeAt e 2 - smoothedConsumption e) = 0
    unfold smoothedConsumption lifetimeResources
    rw [hR]
    ring
  · unfold smoothedConsumption
    ring
  · unfold smoothedConsumption
    constructor <;> intro h <;> linarith

#print axioms LifecycleHouseholdEconomy.consumption_smoothing

/-- **Labour over the lifecycle.** With nonnegative wages
and hours in `[0, 1)`, labour income at each working age
is nonnegative and no more than the full-time wage,
retirement labour income is zero, and the replacement rate
is below one exactly when the pension is below peak labour
income (positive peak labour income). Labour income is a
young-and-peak phenomenon; retirement runs on pension and
dividend. -/
theorem labour_lifecycle {e : LifecycleHousehold}
    (hyw : 0 ≤ e.youngWage) (hpw : 0 ≤ e.peakWage)
    (hyh0 : 0 ≤ e.youngHours) (hyh1 : e.youngHours < 1)
    (hph0 : 0 ≤ e.peakHours) (hph1 : e.peakHours < 1)
    (hpeak : 0 < e.peakWage * e.peakHours) :
    0 ≤ labourIncome e 0 ∧
    labourIncome e 0 ≤ e.youngWage ∧
    0 ≤ labourIncome e 1 ∧
    labourIncome e 1 ≤ e.peakWage ∧
    labourIncome e 2 = 0 ∧
    (replacementRate e < 1
      ↔ e.pension < e.peakWage * e.peakHours) := by
  have h0 : labourIncome e 0
      = e.youngWage * e.youngHours := rfl
  have h1 : labourIncome e 1
      = e.peakWage * e.peakHours := by
    unfold labourIncome
    norm_num
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [h0]
    exact mul_nonneg hyw hyh0
  · rw [h0]
    nlinarith [mul_nonneg hyw (sub_nonneg.mpr hyh1.le)]
  · rw [h1]
    exact mul_nonneg hpw hph0
  · rw [h1]
    nlinarith [mul_nonneg hpw (sub_nonneg.mpr hph1.le)]
  · unfold replacementRate
    rw [div_lt_one hpeak]

#print axioms LifecycleHouseholdEconomy.labour_lifecycle

/-- **Ownership income can carry retirement.** Retirement
income reaches the consumption floor exactly when the
dividend covers the floor--pension gap; at positive owners'
revenue `(1 - wageShare) * revenue`, that is exactly an
ownership-share threshold
`(consumptionFloor - pension) / ((1 - wageShare) * revenue)`.
The share needed for a funded retirement is computed, and
a household below it does not reach the floor on pension
and dividend alone, whatever its wage history was. -/
theorem dividend_sustains_retirement
    {e : LifecycleHousehold}
    (hrev : 0 < (1 - e.wageShare) * e.revenue) :
    (e.consumptionFloor ≤ incomeAt e 2
      ↔ e.consumptionFloor - e.pension ≤ dividend e) ∧
    (e.consumptionFloor ≤ incomeAt e 2
      ↔ (e.consumptionFloor - e.pension)
          / ((1 - e.wageShare) * e.revenue)
        ≤ e.ownershipShare) := by
  have h2 : incomeAt e 2 = e.pension + dividend e := by
    unfold incomeAt labourIncome pensionIncome
    norm_num
  constructor
  · rw [h2]
    constructor <;> intro h <;> linarith
  · rw [h2]
    have hdiv : dividend e
        = ((1 - e.wageShare) * e.revenue)
          * e.ownershipShare := by
      unfold dividend
      ring
    rw [hdiv, div_le_iff₀ hrev]
    constructor <;> intro h <;> linarith

#print axioms LifecycleHouseholdEconomy.dividend_sustains_retirement

/-- **The cited legs, whole.** Landed workers' saving: a
worker holding only the current wage saves exactly when
`β * w > (1 - β) * H` for future-wage value `H`, wants to
borrow when the inequality reverses, and at constant wage
and return above one saves exactly when `β * R > 1`,
consumes the wage at equality, and borrows below it.
Landed CRRA saving: saving is the saving rate times
resources in closed form, the log limit of the rate is
`β / (1 + β)`, and the rate rises with the return when
risk aversion is below one and falls when above one.
Landed hours: optimal hours meet the intratemporal
condition and lie in `[0, 1)`. Landed incidence: household
incomes sum to revenue at every wage share, an assetless
household receives only its wage channel, and an ownership
floor guarantees an income floor. These are cited as proved
in their stages. -/
theorem cited_household_legs :
    (∀ β : ℝ, ∀ w : ℝ, ∀ H : ℝ,
      (0 < w - (1 - β) * (w + H) ↔ (1 - β) * H < β * w) ∧
      (β * w < (1 - β) * H →
        w - (1 - β) * (w + H) < 0)) ∧
    (∀ {β : ℝ} {Rc : ℝ} {wc : ℝ}, 1 < Rc → 0 < wc →
      Rc * (wc / (Rc - 1)) = wc + wc / (Rc - 1) ∧
      (0 < wc - (1 - β) * (wc + wc / (Rc - 1))
        ↔ 1 < β * Rc) ∧
      (wc - (1 - β) * (wc + wc / (Rc - 1)) = 0
        ↔ β * Rc = 1) ∧
      (wc - (1 - β) * (wc + wc / (Rc - 1)) < 0
        ↔ β * Rc < 1)) ∧
    (∀ {ρ : ℝ} {β : ℝ} {y : ℝ} {m : ℝ},
      0 < β → 0 < m →
      y - y / (1 + CRRAOverlapSaving.kap ρ β m)
        = CRRAOverlapSaving.srate ρ β m * y) ∧
    (∀ β : ℝ, ∀ m : ℝ,
      CRRAOverlapSaving.srate 0 β m = β / (1 + β)) ∧
    (∀ {ρ : ℝ} {β : ℝ} {m1 : ℝ} {m2 : ℝ},
      0 < ρ → ρ < 1 → 0 < β → 0 < m1 → m1 < m2 →
      CRRAOverlapSaving.srate ρ β m1
        < CRRAOverlapSaving.srate ρ β m2) ∧
    (∀ {ρ : ℝ} {β : ℝ} {m1 : ℝ} {m2 : ℝ},
      ρ < 0 → 0 < β → 0 < m1 → m1 < m2 →
      CRRAOverlapSaving.srate ρ β m2
        < CRRAOverlapSaving.srate ρ β m1) ∧
    (∀ {w : ℝ} {m : ℝ} {φ : ℝ},
      0 < w → 0 ≤ m → 0 < φ →
      HouseholdPlan.Intra w φ
          (m + w * LabourAllTypes.lopt w m φ)
          (LabourAllTypes.lopt w m φ) ∧
      0 ≤ LabourAllTypes.lopt w m φ ∧
      LabourAllTypes.lopt w m φ < 1) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ),
      (∑ h : H, wsh h = 1) → (∑ h : H, θ h = 1) →
      (∑ h : H, AutomationOwnership.income wsh θ R lam h)
          = R ∧
      ∀ h : H, θ h = 0 →
        AutomationOwnership.income wsh θ R lam h
          = lam * wsh h * R) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ) (m : ℝ) (h : H),
      0 ≤ lam → lam ≤ 1 → 0 ≤ wsh h → 0 ≤ R →
      m ≤ θ h →
      (1 - lam) * m * R
        ≤ AutomationOwnership.income wsh θ R lam h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β w H
    exact ⟨WorkerSaving.saves_iff β w H,
      fun h : β * w < (1 - β) * H =>
        WorkerSaving.borrowing_needed (β := β) (w := w)
          (H := H) h⟩
  · intro β Rc wc hR hw
    exact WorkerSaving.constant_saves_iff (β := β)
      (Rc := Rc) (wc := wc) hR hw
  · intro ρ β y m hβ hm
    exact CRRAOverlapSaving.saving_closed (ρ := ρ)
      (β := β) (y := y) (m := m) hβ hm
  · intro β m
    exact CRRAOverlapSaving.srate_log β m
  · intro ρ β m1 m2 hρ0 hρ1 hβ hm1 h12
    exact CRRAOverlapSaving.srate_strictMono (ρ := ρ)
      (β := β) (m1 := m1) (m2 := m2) hρ0 hρ1 hβ hm1 h12
  · intro ρ β m1 m2 hρ0 hβ hm1 h12
    exact CRRAOverlapSaving.srate_strictAnti (ρ := ρ)
      (β := β) (m1 := m1) (m2 := m2) hρ0 hβ hm1 h12
  · intro w m φ hw hm hφ
    exact ⟨HouseholdPlan.lopt_intra (w := w) (m := m)
        (φ := φ) hw hm hφ,
      (LabourAllTypes.lopt_mem (w := w) (m := m) (φ := φ)
        hw hm hφ).1,
      (LabourAllTypes.lopt_mem (w := w) (m := m) (φ := φ)
        hw hm hφ).2⟩
  · intro H _ wsh θ R lam hw hθ
    exact ⟨AutomationOwnership.income_total wsh θ R lam
        hw hθ,
      fun h : H => fun h0 : θ h = 0 =>
        AutomationOwnership.assetless_income wsh θ R lam
          h h0⟩
  · intro H _ wsh θ R lam m h hlam0 hlam1 hw hR hfloor
    exact AutomationOwnership.income_floor wsh θ R lam m
      h hlam0 hlam1 hw hR hfloor

#print axioms LifecycleHouseholdEconomy.cited_household_legs

/-- **NEGATIVE: positive saving need not accumulate
ownership.** If capital value grows by `growth` while the
household saves `saving`, the resulting share is strictly
below the initial share exactly when saving is below
`ownershipShare * growth`. In particular there are strictly
positive savings at which the share strictly falls: the
household saves, and owns less of the economy than before,
because the capital stock grew faster than its saving.
Lifecycle saving and ownership accumulation are different
statements, separated by capital growth. -/
theorem dilution_NEGATIVE {e : LifecycleHousehold}
    {saving : ℝ} {growth : ℝ}
    (hK : 0 < e.capitalValue) (hg : 0 < growth)
    (_hθ : 0 < e.ownershipShare) :
    (dilutedShare e saving growth < e.ownershipShare
      ↔ saving < e.ownershipShare * growth) ∧
    (0 < saving → saving < e.ownershipShare * growth →
      dilutedShare e saving growth < e.ownershipShare) := by
  have hden : 0 < e.capitalValue + growth := by linarith
  have hiff : dilutedShare e saving growth
        < e.ownershipShare
      ↔ saving < e.ownershipShare * growth := by
    unfold dilutedShare
    rw [div_lt_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  exact ⟨hiff, fun _hs : 0 < saving =>
    fun hlt : saving < e.ownershipShare * growth =>
      hiff.mpr hlt⟩

#print axioms LifecycleHouseholdEconomy.dilution_NEGATIVE

/-- **NEGATIVE: smoothing need not be feasible, and the
borrowing constraint binds the young.** If smoothed
consumption exceeds young resources, every young
consumption respecting no-borrowing (consumption at most
young resources) falls strictly short of the smoothed
level, although lifetime resources exactly fund smoothing
at gross return one. The same holds for any consumption
floor above young resources: no feasible young consumption
reaches the floor. The constraint is timing, not lifetime
resources. -/
theorem borrowing_constraint_NEGATIVE
    {e : LifecycleHousehold}
    (hR : e.grossReturn = 1)
    (hshort : e.initialWealth + incomeAt e 0
      < smoothedConsumption e)
    (hfloor : e.initialWealth + incomeAt e 0
      < e.consumptionFloor) :
    (∀ c0 : ℝ, c0 ≤ e.initialWealth + incomeAt e 0 →
      c0 < smoothedConsumption e) ∧
    (∀ c0 : ℝ, c0 ≤ e.initialWealth + incomeAt e 0 →
      c0 < e.consumptionFloor) ∧
    3 * smoothedConsumption e = lifetimeResources e ∧
    wealthPath e (fun _t : ℕ => smoothedConsumption e) 3
      = 0 := by
  have hsmooth := consumption_smoothing (e := e) hR
  exact ⟨fun c0 : ℝ =>
      fun hc0 : c0 ≤ e.initialWealth + incomeAt e 0 =>
        lt_of_le_of_lt hc0 hshort,
    fun c0 : ℝ =>
      fun hc0 : c0 ≤ e.initialWealth + incomeAt e 0 =>
        lt_of_le_of_lt hc0 hfloor,
    hsmooth.2.1, hsmooth.1⟩

#print axioms LifecycleHouseholdEconomy.borrowing_constraint_NEGATIVE

/-- **NEGATIVE: saving over the lifecycle need not fund
retirement at the floor.** If the consumption floor
exceeds retirement resources, every retirement consumption
at or above the floor ends retirement in strict debt, and
every debt-free retirement consumption falls strictly
below the floor. No consumption choice in retirement
escapes the shortfall; it was decided by accumulated
wealth, pension and dividend against the floor. -/
theorem retirement_shortfall_NEGATIVE
    {e : LifecycleHousehold} {c : ℕ → ℝ}
    (hR : 0 < e.grossReturn)
    (hshort : retirementResources e c
      < e.consumptionFloor) :
    (e.consumptionFloor ≤ c 2 →
      wealthPath e c 3 < 0) ∧
    (0 ≤ wealthPath e c 3 → c 2 < e.consumptionFloor) := by
  have hres : retirementResources e c
      = wealthPath e c 2 + incomeAt e 2 := rfl
  constructor
  · intro hc2
    show e.grossReturn
        * (wealthPath e c 2 + incomeAt e 2 - c 2) < 0
    have hneg : wealthPath e c 2 + incomeAt e 2 - c 2
        < 0 := by linarith
    exact mul_neg_of_pos_of_neg hR hneg
  · intro hnn
    have hnn2 : 0 ≤ e.grossReturn
        * (wealthPath e c 2 + incomeAt e 2 - c 2) := hnn
    have hnn' : 0 ≤ wealthPath e c 2 + incomeAt e 2
        - c 2 :=
      nonneg_of_mul_nonneg_right hnn2 hR
    linarith

#print axioms LifecycleHouseholdEconomy.retirement_shortfall_NEGATIVE

/-- The witness household: young wage `4` at hours `1 / 2`,
peak wage `6` at hours `3 / 4`, pension `1`, gross return
`1` (interest-free storage; the dividend is the return to
ownership), discount `9 / 10`, leisure weight `1`,
ownership share `1 / 4`, revenue `8`, wage share `1 / 2`,
consumption floor `13 / 4`, initial wealth `0`, capital
value `10`. -/
noncomputable def witnessHousehold : LifecycleHousehold where
  youngWage := 4
  youngHours := 1 / 2
  peakWage := 6
  peakHours := 3 / 4
  pension := 1
  grossReturn := 1
  discount := 9 / 10
  leisureWeight := 1
  ownershipShare := 1 / 4
  revenue := 8
  wageShare := 1 / 2
  consumptionFloor := 13 / 4
  initialWealth := 0
  capitalValue := 10

#print axioms LifecycleHouseholdEconomy.witnessHousehold

/-- The witness consumption path: `2` when young, `4` at
peak, `9 / 2` in retirement. -/
noncomputable def witnessConsumption (t : ℕ) : ℝ :=
  if t = 0 then 2
  else if t = 1 then 4
  else 9 / 2

#print axioms LifecycleHouseholdEconomy.witnessConsumption

/-- **Non-vacuity witness.** Every headline quantity and
hypothesis at the witness numbers: dividend `1`, incomes
`3`, `11 / 2`, `2` with retirement labour income `0`,
lifetime resources `21 / 2`, smoothed consumption `7 / 2`
strictly above young resources `3` and the floor `13 / 4`
also above young resources, wealth path `0`, `1`, `5 / 2`,
`0` -- the hump peaking at retirement -- net saving `1`
and `3 / 2`, ownership share `7 / 20` after youth and
`1 / 2` after peak, replacement rate `2 / 9`, retirement
resources `9 / 2` clearing the floor but below `5`,
pension plus dividend `2` below the floor, the dividend
threshold share `9 / 16` above the actual share `1 / 4`,
and dilution: saving `1`, below `ownershipShare * growth
= 5 / 2` at capital growth `10`, moves the share from
`1 / 4` down to `7 / 40`. -/
theorem witness_concrete :
    dividend witnessHousehold = 1 ∧
    incomeAt witnessHousehold 0 = 3 ∧
    incomeAt witnessHousehold 1 = 11 / 2 ∧
    incomeAt witnessHousehold 2 = 2 ∧
    labourIncome witnessHousehold 2 = 0 ∧
    lifetimeResources witnessHousehold = 21 / 2 ∧
    smoothedConsumption witnessHousehold = 7 / 2 ∧
    witnessHousehold.initialWealth
        + incomeAt witnessHousehold 0
      < smoothedConsumption witnessHousehold ∧
    witnessHousehold.initialWealth
        + incomeAt witnessHousehold 0
      < witnessHousehold.consumptionFloor ∧
    wealthPath witnessHousehold witnessConsumption 0
      = 0 ∧
    wealthPath witnessHousehold witnessConsumption 1
      = 1 ∧
    wealthPath witnessHousehold witnessConsumption 2
      = 5 / 2 ∧
    wealthPath witnessHousehold witnessConsumption 3
      = 0 ∧
    wealthPath witnessHousehold witnessConsumption 0
      < wealthPath witnessHousehold witnessConsumption 1 ∧
    wealthPath witnessHousehold witnessConsumption 1
      < wealthPath witnessHousehold witnessConsumption 2 ∧
    wealthPath witnessHousehold witnessConsumption 3
      < wealthPath witnessHousehold witnessConsumption 2 ∧
    netSavingAt witnessHousehold witnessConsumption 0
      = 1 ∧
    netSavingAt witnessHousehold witnessConsumption 1
      = 3 / 2 ∧
    sharePath witnessHousehold witnessConsumption 1
      = 7 / 20 ∧
    sharePath witnessHousehold witnessConsumption 2
      = 1 / 2 ∧
    replacementRate witnessHousehold = 2 / 9 ∧
    retirementResources witnessHousehold
        witnessConsumption = 9 / 2 ∧
    witnessHousehold.consumptionFloor
      ≤ retirementResources witnessHousehold
        witnessConsumption ∧
    retirementResources witnessHousehold
        witnessConsumption < 5 ∧
    incomeAt witnessHousehold 2
      < witnessHousehold.consumptionFloor ∧
    (witnessHousehold.consumptionFloor
        - witnessHousehold.pension)
      / ((1 - witnessHousehold.wageShare)
        * witnessHousehold.revenue) = 9 / 16 ∧
    witnessHousehold.ownershipShare < 9 / 16 ∧
    dilutedShare witnessHousehold 1 10 = 7 / 40 ∧
    dilutedShare witnessHousehold 1 10
      < witnessHousehold.ownershipShare ∧
    (0 : ℝ) < 1 ∧
    (1 : ℝ) < witnessHousehold.ownershipShare * 10 ∧
    0 < witnessHousehold.capitalValue ∧
    0 < witnessHousehold.grossReturn ∧
    1 ≤ witnessHousehold.grossReturn ∧
    0 ≤ witnessHousehold.initialWealth ∧
    0 ≤ witnessHousehold.youngHours ∧
    witnessHousehold.youngHours < 1 ∧
    0 ≤ witnessHousehold.peakHours ∧
    witnessHousehold.peakHours < 1 ∧
    0 < (1 - witnessHousehold.wageShare)
      * witnessHousehold.revenue := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    norm_num [witnessHousehold, witnessConsumption,
      dividend, incomeAt, labourIncome, pensionIncome,
      lifetimeResources, smoothedConsumption, wealthPath,
      netSavingAt, sharePath, replacementRate,
      retirementResources, dilutedShare]

#print axioms LifecycleHouseholdEconomy.witness_concrete

/-- **Headline.** This joins the main lifecycle legs.
Budget identity, smoothed consumption, dividend retirement,
labour lifecycle and ownership accumulation hold together.
PARTIAL. OPEN derivation: hours and saving chosen jointly
from preferences over the lifecycle. -/
theorem lifecycle_headline {e : LifecycleHousehold}
    (c : ℕ → ℝ) (hR : 0 < e.grossReturn)
    (hR1 : e.grossReturn = 1)
    (hrev : 0 < (1 - e.wageShare) * e.revenue)
    (hyw : 0 ≤ e.youngWage) (hpw : 0 ≤ e.peakWage)
    (hyh0 : 0 ≤ e.youngHours) (hyh1 : e.youngHours < 1)
    (hph0 : 0 ≤ e.peakHours) (hph1 : e.peakHours < 1)
    (hpeak : 0 < e.peakWage * e.peakHours)
    (hK : 0 < e.capitalValue) :
    (∀ t : ℕ, wealthPath e c (t + 1)
      = e.grossReturn * savingAt e c t) ∧
    wealthPath e (fun _t : ℕ => smoothedConsumption e) 3
      = 0 ∧
    (e.consumptionFloor ≤ incomeAt e 2
      ↔ e.consumptionFloor - e.pension ≤ dividend e) ∧
    labourIncome e 2 = 0 ∧
    (∀ n : ℕ, sharePath e c n = e.ownershipShare
      + (∑ t ∈ Finset.range n, netSavingAt e c t)
        / e.capitalValue) :=
  ⟨(budget_identity (e := e) (c := c) hR).1,
    (consumption_smoothing (e := e) hR1).1,
    (dividend_sustains_retirement (e := e) hrev).1,
    (labour_lifecycle (e := e) hyw hpw hyh0 hyh1 hph0 hph1
      hpeak).2.2.2.2.1,
    (ownership_accumulation (e := e) (c := c) hK).1⟩

#print axioms LifecycleHouseholdEconomy.lifecycle_headline

/-- **Headline witness.** The witness household and witness
consumption satisfy every headline hypothesis. -/
theorem headline_witness :
    (∀ t : ℕ, wealthPath witnessHousehold
        witnessConsumption (t + 1)
      = witnessHousehold.grossReturn
        * savingAt witnessHousehold witnessConsumption t) ∧
    wealthPath witnessHousehold
        (fun _t : ℕ => smoothedConsumption witnessHousehold) 3
      = 0 ∧
    labourIncome witnessHousehold 2 = 0 :=
  let h := lifecycle_headline (e := witnessHousehold)
    witnessConsumption (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
    (by norm_num [witnessHousehold])
  ⟨h.1, h.2.1, h.2.2.2.1⟩

#print axioms LifecycleHouseholdEconomy.headline_witness

/-- **NEGATIVE.** Drop `grossReturn = 1`. At gross return two
smoothed consumption does not exhaust wealth at date three. -/
theorem headline_NEGATIVE :
    wealthPath { witnessHousehold with grossReturn := 2 }
        (fun _t : ℕ => smoothedConsumption
          { witnessHousehold with grossReturn := 2 }) 3
      ≠ 0 := by
  norm_num [wealthPath, smoothedConsumption,
    lifetimeResources, incomeAt, labourIncome, pensionIncome,
    dividend, witnessHousehold]

#print axioms LifecycleHouseholdEconomy.headline_NEGATIVE

end LifecycleHouseholdEconomy
