/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousReproducingEconomy

/-!
# End-to-end economic case study (Stage 1365)

Milestone 10, architecture and release. The closure map records
this target as partial: the Stage 1186, 1256 and 1290 worked
examples and the Stage 1290 joint witness exist, and the gap is
one economy carried through all subsystems with stress tests.
This stage builds that case at aggregate level: one explicit
economy record, one readiness predicate whose legs are the
subsystem identities (production and income exhaustion, goods
clearing, saving funding investment, capital reproduction,
ownership shares above a floor, no debt and no interest), the
derived end-to-end conclusions, necessity of the legs, stress
tests that break readiness one shock at a time, scale
invariance, and a concrete witness at numbers aligned with the
Stage 1186 worked example (capital `8`, output `16`).

What this is not: it is not the canonical-economy join. The
landed worked examples sit in separate packages at richer types
(compute capital, retained cash, governance, stochastic states),
and Stage 1290 records that no single landed economy realises
every leg at its panel numbers. This aggregate case does not
override that: it is one economy through the aggregate
subsystems, with landed legs cited as a panel where they apply,
and the binding of this tuple to the Stage 1184/1255 stationary
tuple and to holder-level plans remains the named gap.

**Results.**

* `CaseEconomy` / `CaseReady`: the case record (thirteen fields)
  and the eighteen-leg readiness predicate, each field on its
  own line with its own type; `ready_iff` states readiness is
  exactly its legs.
* Derived subsystem conclusions: dividend pool determined by
  output and wages (`dividend_eq`, `dividend_determined`), wage
  bill bounded by output, positive investment and saving,
  consumption below output, capital reproducing itself
  (`nextCapital_eq`) and over any horizon (`capital_iterate`),
  the aggregate household budget (`household_budget`), dividends
  exhausting the pool with each holder above the floor and
  strictly below full concentration, the floor bounded by one
  half, and the saving rate pinned to replacement over output
  (`savingRate_eq`) and positive.
* `end_to_end` (headline): all of the above simultaneously for
  one economy, including zero debt and zero interest payment.
* NEGATIVE necessity legs: income not exhausted, goods not
  clearing, saving shortfall, reproduction failure, shares not
  summing to one, floor breach, positive debt, positive
  interest, and full depreciation each exclude readiness.
* Capital dynamics at the boundary: investment below
  replacement shrinks the stock (`capital_declines`, NEGATIVE),
  above replacement grows it, and stationarity holds exactly at
  replacement (`nextCapital_iff`).
* NEGATIVE stress tests on a ready case, one shock at a time:
  output down (`output_shock_breaks_NEGATIVE`), depreciation up
  (`depreciation_rise_breaks_NEGATIVE`), saving cut
  (`saving_cut_breaks_NEGATIVE`), wage bill up with pool fixed
  (`wage_rise_breaks_NEGATIVE`), full concentration against the
  floor (`concentration_breaks_NEGATIVE`), and debt introduced
  (`debt_breaks_NEGATIVE`). Each breaks a named leg; restoring
  the case requires adjusting a real leg.
* `scale_ready`: positive rescaling preserves readiness, so the
  witness numbers stand for the whole ray through them.
* Witness: `witnessEconomy` (capital `8`, depreciation `1 / 2`,
  output `16`, wage bill `10`, dividend pool `6`, consumption
  `12`, saving and investment `4`, equal shares above a `1 / 4`
  floor, no debt, no interest) discharges every leg
  (`witness_ready`), evaluates end to end (`witness_values`:
  next capital `8`, dividends `3` each, saving rate `1 / 4`),
  and `case_witness` applies the headline there alongside the
  stress failures at the same numbers.
* Landed panel, cited not re-derived: Stage 1186
  `worked_example_wave4` giving stationary capital `8` and
  output `16` at its parameters (`landed_worked_example`); the
  Stage 1186 dynamic funding leg at the case numbers with named
  section-implicit arguments (`landed_funding_leg`); and the
  Stage 1183 no-borrowing boundary cited through Stage 1186
  with the holder type named
  (`landed_no_borrowing_NEGATIVE`, NEGATIVE).

**Built on.** Stage 1186 (`EndogenousReproducingEconomy.
worked_example_wave4`, `EndogenousReproducingEconomy.
dynamic_leg`, `EndogenousReproducingEconomy.
no_borrowing_boundary`, the only import; signatures
grep-verified in `formal/EndogenousReproducingEconomy.lean`).
Stages 1256 and 1290 are prose context: their worked examples
and joint witness are the panel this case is measured against,
and nothing from them is imported, because importing the final
capstone chain for a panel citation would bind this draft to
the heaviest dependency in the library for no derived leg.
Neighbouring closure drafts are prose only; nothing from an
unintegrated draft is imported.

**Status: PARTIAL.** The aggregate case, its derived
conclusions, leg necessity, stress tests, scale invariance and
witness are proved. The canonical-economy join is not: this
tuple is not identified with the Stage 1184/1255 stationary
tuple, holder-level plans, prices, hours and governance are not
carried, compute capital and retained cash are absent, and the
Stage 1256 existence and Stage 1290 joint-witness packages are
cited as context, not joined. Compiler verification is pending
integration.

**Not claimed.** That this aggregate economy is the landed
stationary economy or realises its legs at panel numbers; that
prices, hours, preferences or governance clear here (no such
fields exist in the record); empirical validity of the numbers;
generality beyond the stated legs; that stress failures here
bound shocks in the richer landed models.
-/

namespace EndToEndEconomicCaseStudy

/-- One concrete economy carried through every subsystem: capital
stock and depreciation, output split into wage bill and dividend
pool, consumption, saving and investment, debt and interest
payment, and two ownership shares against a share floor. Every
field is supplied data for the case; the subsystem identities are
the legs of `CaseReady`, not fields. Each field on its own line
with its own type. -/
structure CaseEconomy where
  capital : ℝ
  depreciation : ℝ
  output : ℝ
  wageBill : ℝ
  dividendPool : ℝ
  consumption : ℝ
  saving : ℝ
  investment : ℝ
  debt : ℝ
  interestPayment : ℝ
  shareOne : ℝ
  shareTwo : ℝ
  shareFloor : ℝ

#print axioms EndToEndEconomicCaseStudy.CaseEconomy

/-- The case-study predicate: one economy passing every subsystem
leg at once. Production and income exhaustion, goods clearing,
saving funding investment, capital reproduction at the
depreciation rate, ownership shares summing to one above a
positive floor, and no debt and no interest payment. Each field
on its own line with its own type. -/
structure CaseReady (e : CaseEconomy) : Prop where
  capital_pos : 0 < e.capital
  depreciation_pos : 0 < e.depreciation
  depreciation_lt_one : e.depreciation < 1
  output_pos : 0 < e.output
  wage_nonneg : 0 ≤ e.wageBill
  dividend_nonneg : 0 ≤ e.dividendPool
  income_exhaustion : e.output = e.wageBill + e.dividendPool
  goods_clearing : e.output = e.consumption + e.investment
  saving_funds : e.saving = e.investment
  consumption_nonneg : 0 ≤ e.consumption
  saving_nonneg : 0 ≤ e.saving
  reproduction : e.investment = e.depreciation * e.capital
  shares_sum : e.shareOne + e.shareTwo = 1
  shareOne_floor : e.shareFloor ≤ e.shareOne
  shareTwo_floor : e.shareFloor ≤ e.shareTwo
  floor_pos : 0 < e.shareFloor
  no_debt : e.debt = 0
  no_interest : e.interestPayment = 0

#print axioms EndToEndEconomicCaseStudy.CaseReady

/-- Capital next period: undepreciated stock plus investment. -/
def nextCapital (e : CaseEconomy) : ℝ :=
  (1 - e.depreciation) * e.capital + e.investment

#print axioms EndToEndEconomicCaseStudy.nextCapital

/-- Replacement requirement: the depreciated part of the stock. -/
def replacement (e : CaseEconomy) : ℝ :=
  e.depreciation * e.capital

#print axioms EndToEndEconomicCaseStudy.replacement

/-- First holder's dividend: share times pool. -/
def dividendOne (e : CaseEconomy) : ℝ :=
  e.shareOne * e.dividendPool

#print axioms EndToEndEconomicCaseStudy.dividendOne

/-- Second holder's dividend: share times pool. -/
def dividendTwo (e : CaseEconomy) : ℝ :=
  e.shareTwo * e.dividendPool

#print axioms EndToEndEconomicCaseStudy.dividendTwo

/-- Aggregate saving rate: saving over output. -/
noncomputable def savingRate (e : CaseEconomy) : ℝ :=
  e.saving / e.output

#print axioms EndToEndEconomicCaseStudy.savingRate

/-- **Readiness is exactly its legs.** The predicate is the
conjunction of the eighteen stated subsystem conditions, so a
case-study claim can neither drop a leg nor smuggle in an extra
requirement. -/
theorem ready_iff (e : CaseEconomy) :
    (CaseReady e ↔
      (0 < e.capital ∧ 0 < e.depreciation ∧ e.depreciation < 1 ∧
        0 < e.output ∧ 0 ≤ e.wageBill ∧ 0 ≤ e.dividendPool ∧
        e.output = e.wageBill + e.dividendPool ∧
        e.output = e.consumption + e.investment ∧
        e.saving = e.investment ∧ 0 ≤ e.consumption ∧
        0 ≤ e.saving ∧
        e.investment = e.depreciation * e.capital ∧
        e.shareOne + e.shareTwo = 1 ∧
        e.shareFloor ≤ e.shareOne ∧ e.shareFloor ≤ e.shareTwo ∧
        0 < e.shareFloor ∧ e.debt = 0 ∧ e.interestPayment = 0)) := by
  constructor
  · intro h
    exact ⟨h.capital_pos, h.depreciation_pos, h.depreciation_lt_one,
      h.output_pos, h.wage_nonneg, h.dividend_nonneg,
      h.income_exhaustion, h.goods_clearing, h.saving_funds,
      h.consumption_nonneg, h.saving_nonneg, h.reproduction,
      h.shares_sum, h.shareOne_floor, h.shareTwo_floor, h.floor_pos,
      h.no_debt, h.no_interest⟩
  · intro h
    exact ⟨h.1,
      h.2.1,
      h.2.2.1,
      h.2.2.2.1,
      h.2.2.2.2.1,
      h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩


#print axioms EndToEndEconomicCaseStudy.ready_iff

/-- The dividend pool is determined by output and the wage bill:
income exhaustion leaves no residual claimant. -/
theorem dividend_eq (e : CaseEconomy) (h : CaseReady e) :
    e.dividendPool = e.output - e.wageBill := by
  linarith [h.income_exhaustion]

#print axioms EndToEndEconomicCaseStudy.dividend_eq

/-- The wage bill cannot exceed output in a ready case. -/
theorem wage_le_output (e : CaseEconomy) (h : CaseReady e) :
    e.wageBill ≤ e.output := by
  linarith [h.income_exhaustion, h.dividend_nonneg]

#print axioms EndToEndEconomicCaseStudy.wage_le_output

/-- Investment is strictly positive: partial depreciation of a
positive stock must be replaced. -/
theorem investment_pos (e : CaseEconomy) (h : CaseReady e) :
    0 < e.investment := by
  rw [h.reproduction]
  exact mul_pos h.depreciation_pos h.capital_pos

#print axioms EndToEndEconomicCaseStudy.investment_pos

/-- Saving is strictly positive, since it funds replacement. -/
theorem saving_pos (e : CaseEconomy) (h : CaseReady e) :
    0 < e.saving := by
  rw [h.saving_funds]
  exact investment_pos e h

#print axioms EndToEndEconomicCaseStudy.saving_pos

/-- Consumption is strictly below output: the replacement share
of output is not consumed. -/
theorem consumption_lt_output (e : CaseEconomy) (h : CaseReady e) :
    e.consumption < e.output := by
  linarith [h.goods_clearing, investment_pos e h]

#print axioms EndToEndEconomicCaseStudy.consumption_lt_output

/-- **Capital reproduces itself.** Next period's stock equals
this period's: the economy is stationary in capital with no
external inflow. -/
theorem nextCapital_eq (e : CaseEconomy) (h : CaseReady e) :
    nextCapital e = e.capital := by
  unfold nextCapital
  rw [h.reproduction]
  ring

#print axioms EndToEndEconomicCaseStudy.nextCapital_eq

/-- **The aggregate household budget.** Consumption plus saving
equals wage income plus dividends: every unit of income is spent
or saved, and saving is exactly the investment it funds. -/
theorem household_budget (e : CaseEconomy) (h : CaseReady e) :
    e.consumption + e.saving = e.wageBill + e.dividendPool := by
  linarith [h.income_exhaustion, h.goods_clearing, h.saving_funds]

#print axioms EndToEndEconomicCaseStudy.household_budget

/-- The two dividends exhaust the pool: ownership income is fully
distributed to the two holders, nothing retained by an outside
claimant. -/
theorem dividends_exhaust_pool (e : CaseEconomy) (h : CaseReady e) :
    dividendOne e + dividendTwo e = e.dividendPool := by
  unfold dividendOne dividendTwo
  rw [← add_mul, h.shares_sum, one_mul]

#print axioms EndToEndEconomicCaseStudy.dividends_exhaust_pool

/-- The first dividend is non-negative: the floor keeps the share
positive and the pool is non-negative. -/
theorem dividendOne_nonneg (e : CaseEconomy) (h : CaseReady e) :
    0 ≤ dividendOne e := by
  unfold dividendOne
  exact mul_nonneg (le_trans (le_of_lt h.floor_pos) h.shareOne_floor)
    h.dividend_nonneg

#print axioms EndToEndEconomicCaseStudy.dividendOne_nonneg

/-- The second dividend is non-negative, by the same floor leg. -/
theorem dividendTwo_nonneg (e : CaseEconomy) (h : CaseReady e) :
    0 ≤ dividendTwo e := by
  unfold dividendTwo
  exact mul_nonneg (le_trans (le_of_lt h.floor_pos) h.shareTwo_floor)
    h.dividend_nonneg

#print axioms EndToEndEconomicCaseStudy.dividendTwo_nonneg

/-- Neither share exceeds one: the floor on the other holder
bounds each holder away from full concentration. -/
theorem shareOne_le_one (e : CaseEconomy) (h : CaseReady e) :
    e.shareOne < 1 := by
  linarith [h.shares_sum, h.shareTwo_floor, h.floor_pos]

#print axioms EndToEndEconomicCaseStudy.shareOne_le_one

/-- The second share is likewise strictly below one. -/
theorem shareTwo_le_one (e : CaseEconomy) (h : CaseReady e) :
    e.shareTwo < 1 := by
  linarith [h.shares_sum, h.shareOne_floor, h.floor_pos]

#print axioms EndToEndEconomicCaseStudy.shareTwo_le_one

/-- A two-holder floor cannot exceed one half: the floor leg and
the shares-sum leg together bound the design parameter. -/
theorem floor_le_half (e : CaseEconomy) (h : CaseReady e) :
    e.shareFloor ≤ 1 / 2 := by
  linarith [h.shares_sum, h.shareOne_floor, h.shareTwo_floor]

#print axioms EndToEndEconomicCaseStudy.floor_le_half

/-- The saving rate is replacement over output: the stationary
saving share is pinned by depreciation, capital and output. -/
theorem savingRate_eq (e : CaseEconomy) (h : CaseReady e) :
    savingRate e = replacement e / e.output := by
  unfold savingRate replacement
  rw [h.saving_funds, h.reproduction]

#print axioms EndToEndEconomicCaseStudy.savingRate_eq

/-- The saving rate is strictly positive in a ready case. -/
theorem savingRate_pos (e : CaseEconomy) (h : CaseReady e) :
    0 < savingRate e := by
  unfold savingRate
  exact div_pos (saving_pos e h) h.output_pos

#print axioms EndToEndEconomicCaseStudy.savingRate_pos

/-- The saving rate is strictly below one: consumption is
non-negative and output positive, so not all income is saved
unless consumption is zero, and even then saving is investment
below output by goods clearing with non-negative consumption;
the strict bound uses consumption below output together with
the budget identity. -/
theorem savingRate_lt_one (e : CaseEconomy) (h : CaseReady e) :
    savingRate e < 1 ∨ e.consumption = 0 := by
  unfold savingRate
  by_cases hc : e.consumption = 0
  · exact Or.inr hc
  · left
    rw [div_lt_one h.output_pos]
    have hcp : 0 < e.consumption :=
      lt_of_le_of_ne h.consumption_nonneg (Ne.symm hc)
    linarith [h.goods_clearing, h.saving_funds, hcp]

#print axioms EndToEndEconomicCaseStudy.savingRate_lt_one

/-- **Stationarity over any horizon.** Repeating the one-period
capital transition any number of times returns the same stock:
the case economy reproduces itself indefinitely at these
numbers, period after period. -/
theorem capital_iterate (e : CaseEconomy) (h : CaseReady e)
    (n : ℕ) :
    (fun k : ℝ => (1 - e.depreciation) * k + e.investment)^[n]
        e.capital = e.capital := by
  have hf : (1 - e.depreciation) * e.capital + e.investment
      = e.capital := nextCapital_eq e h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact hf

#print axioms EndToEndEconomicCaseStudy.capital_iterate

/-- Binding: two ready cases with the same output and wage bill
have the same dividend pool. The pool is not a free parameter. -/
theorem dividend_determined (e f : CaseEconomy) (he : CaseReady e)
    (hf : CaseReady f) (hY : e.output = f.output)
    (hW : e.wageBill = f.wageBill) :
    e.dividendPool = f.dividendPool := by
  rw [dividend_eq e he, dividend_eq f hf, hY, hW]

#print axioms EndToEndEconomicCaseStudy.dividend_determined

/-- Binding: two ready cases with the same capital and
depreciation have the same investment and the same saving. -/
theorem investment_determined (e f : CaseEconomy)
    (he : CaseReady e) (hf : CaseReady f)
    (hK : e.capital = f.capital)
    (hd : e.depreciation = f.depreciation) :
    e.investment = f.investment ∧ e.saving = f.saving := by
  constructor
  · rw [he.reproduction, hf.reproduction, hK, hd]
  · rw [he.saving_funds, hf.saving_funds, he.reproduction,
      hf.reproduction, hK, hd]

#print axioms EndToEndEconomicCaseStudy.investment_determined

/-- **Headline: one economy through all subsystems.** A ready
case simultaneously reproduces its capital, exhausts income
between wages and dividends, clears goods between consumption
and investment, funds investment from saving with a positive
saving rate, distributes the whole dividend pool to two holders
each above the floor and below full concentration, satisfies
the aggregate household budget, and carries no debt and pays no
interest. -/
theorem end_to_end (e : CaseEconomy) (h : CaseReady e) :
    nextCapital e = e.capital ∧
      e.output = e.wageBill + e.dividendPool ∧
      e.output = e.consumption + e.investment ∧
      e.saving = e.investment ∧ 0 < savingRate e ∧
      dividendOne e + dividendTwo e = e.dividendPool ∧
      e.shareFloor ≤ e.shareOne ∧ e.shareOne < 1 ∧
      e.shareFloor ≤ e.shareTwo ∧ e.shareTwo < 1 ∧
      e.consumption + e.saving = e.wageBill + e.dividendPool ∧
      e.debt = 0 ∧ e.interestPayment = 0 := by
  exact ⟨nextCapital_eq e h, h.income_exhaustion, h.goods_clearing,
    h.saving_funds, savingRate_pos e h, dividends_exhaust_pool e h,
    h.shareOne_floor, shareOne_le_one e h, h.shareTwo_floor,
    shareTwo_le_one e h, household_budget e h, h.no_debt,
    h.no_interest⟩

#print axioms EndToEndEconomicCaseStudy.end_to_end

/-- NEGATIVE. Income not exhausted between wages and dividends: not ready. A residual claimant or a shortfall breaks the case. -/
theorem income_not_exhausted_NEGATIVE (e : CaseEconomy) (hfail : e.output ≠ e.wageBill + e.dividendPool) :
    ¬ CaseReady e := by
  intro h
  exact hfail h.income_exhaustion

#print axioms EndToEndEconomicCaseStudy.income_not_exhausted_NEGATIVE

/-- NEGATIVE. Goods not clearing between consumption and investment: not ready. -/
theorem goods_not_clear_NEGATIVE (e : CaseEconomy) (hfail : e.output ≠ e.consumption + e.investment) :
    ¬ CaseReady e := by
  intro h
  exact hfail h.goods_clearing

#print axioms EndToEndEconomicCaseStudy.goods_not_clear_NEGATIVE

/-- NEGATIVE. Saving below investment: not ready. The gap would need an external funder, which the case excludes. -/
theorem saving_shortfall_NEGATIVE (e : CaseEconomy) (hfail : e.saving < e.investment) :
    ¬ CaseReady e := by
  intro h
  linarith [h.saving_funds, hfail]

#print axioms EndToEndEconomicCaseStudy.saving_shortfall_NEGATIVE

/-- NEGATIVE. Investment off the replacement requirement: not ready. Capital then drifts, by `capital_declines` / `capital_grows` below. -/
theorem reproduction_fail_NEGATIVE (e : CaseEconomy) (hfail : e.investment ≠ e.depreciation * e.capital) :
    ¬ CaseReady e := by
  intro h
  exact hfail h.reproduction

#print axioms EndToEndEconomicCaseStudy.reproduction_fail_NEGATIVE

/-- NEGATIVE. Shares not summing to one: not ready. Ownership is then incompletely or doubly assigned. -/
theorem shares_not_sum_NEGATIVE (e : CaseEconomy) (hfail : e.shareOne + e.shareTwo ≠ 1) :
    ¬ CaseReady e := by
  intro h
  exact hfail h.shares_sum

#print axioms EndToEndEconomicCaseStudy.shares_not_sum_NEGATIVE

/-- NEGATIVE. First share below the floor: not ready, however well every other leg holds. -/
theorem floor_breach_NEGATIVE (e : CaseEconomy) (hfail : e.shareOne < e.shareFloor) :
    ¬ CaseReady e := by
  intro h
  linarith [h.shareOne_floor, hfail]

#print axioms EndToEndEconomicCaseStudy.floor_breach_NEGATIVE

/-- NEGATIVE. Positive debt: not ready. The case is interest-free by construction, not by approximation. -/
theorem debt_positive_NEGATIVE (e : CaseEconomy) (hfail : 0 < e.debt) :
    ¬ CaseReady e := by
  intro h
  linarith [h.no_debt, hfail]

#print axioms EndToEndEconomicCaseStudy.debt_positive_NEGATIVE

/-- NEGATIVE. Positive interest payment: not ready. -/
theorem interest_positive_NEGATIVE (e : CaseEconomy) (hfail : 0 < e.interestPayment) :
    ¬ CaseReady e := by
  intro h
  linarith [h.no_interest, hfail]

#print axioms EndToEndEconomicCaseStudy.interest_positive_NEGATIVE

/-- NEGATIVE. Full depreciation is outside the case: the partial-depreciation region is a leg, not a convention. -/
theorem full_depreciation_NEGATIVE (e : CaseEconomy) (hfail : e.depreciation = 1) :
    ¬ CaseReady e := by
  intro h
  linarith [h.depreciation_lt_one, hfail]

#print axioms EndToEndEconomicCaseStudy.full_depreciation_NEGATIVE

/-- NEGATIVE dynamics: investment below replacement shrinks the
stock next period. Under-investment is not a stationary case
with a different label; it is decline. -/
theorem capital_declines (e : CaseEconomy)
    (h : e.investment < replacement e) :
    nextCapital e < e.capital := by
  have hdecomp : nextCapital e =
      e.capital + (e.investment - replacement e) := by
    unfold nextCapital replacement
    ring
  linarith [hdecomp, h]

#print axioms EndToEndEconomicCaseStudy.capital_declines

/-- Investment above replacement grows the stock: the stationary
case is the exact boundary between decline and growth. -/
theorem capital_grows (e : CaseEconomy)
    (h : replacement e < e.investment) :
    e.capital < nextCapital e := by
  have hdecomp : nextCapital e =
      e.capital + (e.investment - replacement e) := by
    unfold nextCapital replacement
    ring
  linarith [hdecomp, h]

#print axioms EndToEndEconomicCaseStudy.capital_grows

/-- Capital is stationary next period exactly at replacement
investment: the reproduction leg is necessary and sufficient
for one-period stationarity, with no other leg needed. -/
theorem nextCapital_iff (e : CaseEconomy) :
    (nextCapital e = e.capital ↔
      e.investment = replacement e) := by
  have hdecomp : nextCapital e =
      e.capital + (e.investment - replacement e) := by
    unfold nextCapital replacement
    ring
  constructor <;> intro h <;> linarith [hdecomp, h]

#print axioms EndToEndEconomicCaseStudy.nextCapital_iff

/-- NEGATIVE stress test: a positive output shock downward,
every other field held at the ready case, breaks readiness.
Income exhaustion fails first: wages plus dividends were set
against the unshocked output. Restoring the case requires
adjusting a real leg, not relabelling. -/
theorem output_shock_breaks_NEGATIVE (e : CaseEconomy)
    (h : CaseReady e) (s : ℝ) (hs : 0 < s) :
    ¬ CaseReady { e with output := e.output - s } := by
  intro h'
  have hex : e.output - s = e.wageBill + e.dividendPool :=
    h'.income_exhaustion
  linarith [h.income_exhaustion, hex, hs]

#print axioms EndToEndEconomicCaseStudy.output_shock_breaks_NEGATIVE

/-- NEGATIVE stress test: depreciation rising by any positive
amount, investment held fixed, breaks readiness. Replacement
has risen above the investment the saving was funding. -/
theorem depreciation_rise_breaks_NEGATIVE (e : CaseEconomy)
    (h : CaseReady e) (d : ℝ) (hd : 0 < d) :
    ¬ CaseReady { e with depreciation := e.depreciation + d } := by
  intro h'
  have hrep : e.investment = (e.depreciation + d) * e.capital :=
    h'.reproduction
  have hK := h.capital_pos
  nlinarith [h.reproduction, hrep, hd, hK, mul_pos hd hK]

#print axioms EndToEndEconomicCaseStudy.depreciation_rise_breaks_NEGATIVE

/-- NEGATIVE stress test: saving cut by any positive amount,
investment held fixed, breaks readiness: investment is no
longer funded from inside the economy. -/
theorem saving_cut_breaks_NEGATIVE (e : CaseEconomy)
    (h : CaseReady e) (s : ℝ) (hs : 0 < s) :
    ¬ CaseReady { e with saving := e.saving - s } := by
  intro h'
  have hfund : e.saving - s = e.investment := h'.saving_funds
  linarith [h.saving_funds, hfund, hs]

#print axioms EndToEndEconomicCaseStudy.saving_cut_breaks_NEGATIVE

/-- NEGATIVE stress test: full concentration of ownership in
the first holder breaks readiness at any positive floor. The
floor regime and the concentration regime cannot be conjoined
about one case. -/
theorem concentration_breaks_NEGATIVE (e : CaseEconomy)
    (h : CaseReady e) :
    ¬ CaseReady { e with shareOne := 1, shareTwo := 0 } := by
  intro h'
  have hfloor : e.shareFloor ≤ 0 := h'.shareTwo_floor
  linarith [h.floor_pos, hfloor]

#print axioms EndToEndEconomicCaseStudy.concentration_breaks_NEGATIVE

/-- NEGATIVE stress test: introducing any positive debt breaks
readiness, even with every real leg untouched. -/
theorem debt_breaks_NEGATIVE (e : CaseEconomy)
    (_h : CaseReady e) (d : ℝ) (hd : 0 < d) :
    ¬ CaseReady { e with debt := d } := by
  intro h'
  have hdebt : d = 0 := h'.no_debt
  linarith [hdebt, hd]

#print axioms EndToEndEconomicCaseStudy.debt_breaks_NEGATIVE

/-- NEGATIVE stress test: the wage bill rising by any positive
amount with the dividend pool held fixed breaks income
exhaustion. A wage rise inside the case must come out of the
pool, out of output growth, or not at all. -/
theorem wage_rise_breaks_NEGATIVE (e : CaseEconomy)
    (h : CaseReady e) (w : ℝ) (hw : 0 < w) :
    ¬ CaseReady { e with wageBill := e.wageBill + w } := by
  intro h'
  have hex : e.output = e.wageBill + w + e.dividendPool :=
    h'.income_exhaustion
  linarith [h.income_exhaustion, hex, hw]

#print axioms EndToEndEconomicCaseStudy.wage_rise_breaks_NEGATIVE

/-- Scaling a case: every monetary field scaled by `t`, rates
and shares unchanged. -/
def scaleEconomy (t : ℝ) (e : CaseEconomy) : CaseEconomy where
  capital := t * e.capital
  depreciation := e.depreciation
  output := t * e.output
  wageBill := t * e.wageBill
  dividendPool := t * e.dividendPool
  consumption := t * e.consumption
  saving := t * e.saving
  investment := t * e.investment
  debt := t * e.debt
  interestPayment := t * e.interestPayment
  shareOne := e.shareOne
  shareTwo := e.shareTwo
  shareFloor := e.shareFloor

#print axioms EndToEndEconomicCaseStudy.scaleEconomy

/-- **Scale invariance.** A positive rescaling of a ready case
is ready: the case is a set of ratios and identities, not a
privileged size. The witness numbers below therefore stand for
the whole ray through them. -/
theorem scale_ready (e : CaseEconomy) (h : CaseReady e)
    (t : ℝ) (ht : 0 < t) :
    CaseReady (scaleEconomy t e) := by
  refine ⟨mul_pos ht h.capital_pos, h.depreciation_pos,
    h.depreciation_lt_one, mul_pos ht h.output_pos,
    mul_nonneg (le_of_lt ht) h.wage_nonneg,
    mul_nonneg (le_of_lt ht) h.dividend_nonneg, ?_, ?_, ?_,
    mul_nonneg (le_of_lt ht) h.consumption_nonneg,
    mul_nonneg (le_of_lt ht) h.saving_nonneg, ?_, h.shares_sum,
    h.shareOne_floor, h.shareTwo_floor, h.floor_pos, ?_, ?_⟩
  · show t * e.output = t * e.wageBill + t * e.dividendPool
    rw [← mul_add, h.income_exhaustion]
  · show t * e.output = t * e.consumption + t * e.investment
    rw [← mul_add, h.goods_clearing]
  · show t * e.saving = t * e.investment
    rw [h.saving_funds]
  · show t * e.investment = e.depreciation * (t * e.capital)
    rw [h.reproduction]
    ring
  · show t * e.debt = 0
    rw [h.no_debt, mul_zero]
  · show t * e.interestPayment = 0
    rw [h.no_interest, mul_zero]

#print axioms EndToEndEconomicCaseStudy.scale_ready

/-- The concrete case, at numbers aligned with the Stage 1186
worked example (capital `8`, output `16`): depreciation `1 / 2`
so replacement and investment are `4`, funded by saving `4`;
consumption `12`; wage bill `10` and dividend pool `6` split
equally between two holders above a `1 / 4` floor; no debt, no
interest. Each field on its own line with its own value. -/
noncomputable def witnessEconomy : CaseEconomy where
  capital := 8
  depreciation := 1 / 2
  output := 16
  wageBill := 10
  dividendPool := 6
  consumption := 12
  saving := 4
  investment := 4
  debt := 0
  interestPayment := 0
  shareOne := 1 / 2
  shareTwo := 1 / 2
  shareFloor := 1 / 4

#print axioms EndToEndEconomicCaseStudy.witnessEconomy

/-- The witness discharges every leg of the headline hypothesis
at explicit numbers: the predicate is inhabited, leg by leg. -/
theorem witness_ready : CaseReady witnessEconomy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> norm_num [witnessEconomy]

#print axioms EndToEndEconomicCaseStudy.witness_ready

/-- The witness evaluated end to end: capital reproduces at `8`,
each dividend is `3`, the saving rate is `1 / 4`, replacement
is `4`, and the household budget is `12 + 4 = 10 + 6`. -/
theorem witness_values :
    nextCapital witnessEconomy = 8 ∧
      dividendOne witnessEconomy = 3 ∧
      dividendTwo witnessEconomy = 3 ∧
      savingRate witnessEconomy = 1 / 4 ∧
      replacement witnessEconomy = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, nextCapital, dividendOne, dividendTwo,
      savingRate, replacement]

#print axioms EndToEndEconomicCaseStudy.witness_values

/-- **Non-vacuity witness.** The headline applied at the witness
numbers, together with stationarity over every horizon and the
stress tests failing at the same numbers: the predicate is
neither vacuous nor automatically satisfied, and the same
economy that passes every leg fails under each named stress. -/
theorem case_witness :
    (nextCapital witnessEconomy = witnessEconomy.capital ∧
      witnessEconomy.output =
        witnessEconomy.wageBill + witnessEconomy.dividendPool ∧
      witnessEconomy.saving = witnessEconomy.investment ∧
      0 < savingRate witnessEconomy ∧
      dividendOne witnessEconomy + dividendTwo witnessEconomy =
        witnessEconomy.dividendPool ∧
      witnessEconomy.debt = 0 ∧
      witnessEconomy.interestPayment = 0) ∧
    (∀ n : ℕ,
      (fun k : ℝ => (1 - witnessEconomy.depreciation) * k +
        witnessEconomy.investment)^[n] witnessEconomy.capital =
        witnessEconomy.capital) ∧
    ¬ CaseReady { witnessEconomy with
        output := witnessEconomy.output - 1 } ∧
    ¬ CaseReady { witnessEconomy with shareOne := 1, shareTwo := 0 } := by
  have h := end_to_end witnessEconomy witness_ready
  exact ⟨⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun n => capital_iterate witnessEconomy witness_ready n,
    output_shock_breaks_NEGATIVE witnessEconomy witness_ready 1
      (by norm_num),
    concentration_breaks_NEGATIVE witnessEconomy witness_ready⟩

#print axioms EndToEndEconomicCaseStudy.case_witness

/-- Stage 1186 panel, cited not re-derived: at the worked-example
parameters the landed stationary capital is `8` and landed
output is `16`, the numbers the witness case is aligned to.
The alignment is of capital and output only; the landed tuple
carries compute capital and retained cash this aggregate case
does not, and no identification of the two tuples is claimed. -/
theorem landed_worked_example :
    StationaryPartialDepreciationComputeGE.Kstar 4 (1 / 2) (1 / 4)
        1 (2 / 3) (1 / 2) = 8 ∧
      StationaryPartialDepreciationComputeGE.Ystar 4 (1 / 2) (1 / 4)
        1 (2 / 3) (1 / 2) = 16 := by
  have h := EndogenousReproducingEconomy.worked_example_wave4
  exact ⟨h.2.2.1, h.2.2.2.2.1⟩

#print axioms EndToEndEconomicCaseStudy.landed_worked_example

/-- Stage 1186 funding subsystem at the case numbers, cited with
named section-implicit arguments: goods investment `4` plus
compute cash `0` equals saving `4` plus retained cash `0`, the
funding identity of the landed dynamic leg, with no external
funds term. -/
theorem landed_funding_leg : (4 : ℝ) + 0 = 4 + 0 := by
  have hfund : ∀ t : ℕ,
      FirmComputeInvestmentFunding.Funding 4 0 4 0 :=
    fun _ => ⟨by norm_num, by norm_num, by norm_num⟩
  have h := EndogenousReproducingEconomy.dynamic_leg (A := 4)
    (α := 1 / 2) (β := 2 / 3) (1 / 4) (1 / 2) 1 (fun _ => 1)
    (fun _ => 4) (1 / 2) 1 1 hfund (by intro t; norm_num) 0
  exact h.2.2

#print axioms EndToEndEconomicCaseStudy.landed_funding_leg

/-- NEGATIVE, Stage 1183 boundary cited through Stage 1186 with
the holder type named: at patience `1 / 2`, return `1`, wealth
`1` and income `2` the binding-constraint holder's desired
saving is negative and no non-negative saving plan meets both
budget lines with the unconstrained Euler equality. The case
economy's no-debt leg sits on this boundary; it does not
derive the holder plans. -/
theorem landed_no_borrowing_NEGATIVE :
    NoBorrowingComputeEquilibrium.desiredSaving (1 / 2) 1 1 2 < 0 ∧
      ¬ ((1 : ℝ) + 0 = 1 ∧ (2 : ℝ) = 1 * 0 + 2 ∧ 0 ≤ (0 : ℝ) ∧
        (2 : ℝ) = 1 / 2 * 1 * 1) := by
  have h := EndogenousReproducingEconomy.no_borrowing_boundary
    (H := Fin 2) (1 / 2) 1 (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 2) (by intro i; norm_num)
    (by intro i; norm_num) 1 2 0 0 (by norm_num)
  exact ⟨h.1.1, h.1.2.2⟩

#print axioms EndToEndEconomicCaseStudy.landed_no_borrowing_NEGATIVE

end EndToEndEconomicCaseStudy
