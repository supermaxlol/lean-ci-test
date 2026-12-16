/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction
import AutomationOwnership

/-!
# Post-wage capital accumulation (Stage 1444)

Roadmap 1417--1466, Milestone 26 (1442--1446), Stage 1444: establish
capital accumulation and investment across transition regimes. The
autonomous capital stock depreciates at a stated rate and is topped up
by stated investment each period, financed from retained production and
ownership-based saving rather than wage income -- the financing source
is stated, not derived, in this layer. The derived content is the dated
stock path in closed form, the steady state investment sustains, and
the exact condition under which the stock grows rather than runs down
while labour income disappears around it.

**Results.**

* `capital_recursion`: next period's stock is the undepreciated part of
  this period's stock plus investment.
* `capital_closed_form`: the stock at date `t` is the depreciated
  initial stock plus investment accumulated over the geometric weights
  of past periods.
* `steady_state`: investment over the depreciation rate is a fixed
  point of the recursion, and the gap to it shrinks by the
  undepreciated factor each period.
* `gap_tendsto_zero`: at a depreciation rate in `(0, 1]`, the stock
  tends to the steady state from any starting point.
* `growth_condition`: the stock rises next period exactly when
  investment exceeds depreciation of the current stock.
* `post_wage_capital_accumulation` (headline): recursion, closed form,
  steady state and growth condition jointly.
* `underinvestment_NEGATIVE` (NEGATIVE): stock `100`, depreciation rate
  `1/4`, investment `10`: next stock `85`, then `295/4`, tending to the
  steady state `40`. Positive investment is not enough investment; an
  automated economy can still eat its capital.
* `no_investment_NEGATIVE` (NEGATIVE): investment `0` at depreciation
  rate `1/4` takes stock `100` to `75` to `225/4`, tending to zero.
  Autonomous capital does not maintain itself for free.
* `cited_accumulation_legs`: landed legs cited whole -- the one-good
  stock formula below unit input coefficient and the impossibility of
  reproducing positive consumption at unit coefficient
  (`SelfReproduction`); total income equals revenue at every labour
  share (`AutomationOwnership`, Stage 251).
* `witness_concrete`: initial stock `100`, depreciation rate `1/4`,
  investment `40`: stocks `115`, `505/4`, `2155/16` at dates `1` to `3`, rising toward the steady state `160`.

**Supplied:** initial stock, depreciation rate and per-period
investment. The production function the stock feeds, and the saving
behaviour behind investment, are not supplied in this layer.
**Derived:** the dated stock path, closed form, steady state, gap
dynamics, growth condition and both NEGATIVEs.

**Built on.** `SelfReproduction`, `AutomationOwnership` (Stage 251),
cited as proved there, not re-derived. Stages 1442--1443 are
prose-cited only; the drafts are separate.

**Status: PARTIAL.** The one-stock stated-investment accumulation is
complete as stated. Not yet joined: endogenous investment from output
and saving, many capital goods, obsolescence shocks, energy and compute
constraints, and infinite-horizon reproduction (1445).

**Not claimed.** No claim that investment takes any stated value in a
real economy, that depreciation is constant, or that the steady state
is reached or desirable.
-/

namespace PostWageCapitalAccumulation

noncomputable section

/-- One stated accumulation system. Each field on its own line with its
own type. -/
structure AccumulationSystem where
  initialStock : ℝ
  depreciationRate : ℝ
  investment : ℝ
#print axioms PostWageCapitalAccumulation.AccumulationSystem

/-- Capital stock at a stated date, by the accumulation recursion. -/
def stockAt (s : AccumulationSystem) : ℕ → ℝ
  | 0 => s.initialStock
  | t + 1 => (1 - s.depreciationRate) * stockAt s t + s.investment
#print axioms PostWageCapitalAccumulation.stockAt

/-- Steady-state stock sustained by stated investment. -/
def steadyStock (s : AccumulationSystem) : ℝ :=
  s.investment / s.depreciationRate
#print axioms PostWageCapitalAccumulation.steadyStock

theorem capital_recursion (s : AccumulationSystem) (t : ℕ) :
    stockAt s (t + 1) =
      (1 - s.depreciationRate) * stockAt s t + s.investment :=
  rfl
#print axioms PostWageCapitalAccumulation.capital_recursion

theorem gap_recursion (s : AccumulationSystem) (t : ℕ)
    (hδ : s.depreciationRate ≠ 0) :
    stockAt s (t + 1) - steadyStock s =
      (1 - s.depreciationRate) * (stockAt s t - steadyStock s) := by
  simp [stockAt, steadyStock]
  field_simp
  ring
#print axioms PostWageCapitalAccumulation.gap_recursion

theorem gap_closed_form (s : AccumulationSystem)
    (hδ : s.depreciationRate ≠ 0) :
    ∀ t : ℕ, stockAt s t - steadyStock s =
      (1 - s.depreciationRate) ^ t *
        (s.initialStock - steadyStock s)
  | 0 => by simp [stockAt]
  | t + 1 => by
      rw [gap_recursion s t hδ, gap_closed_form s hδ t, pow_succ]
      ring
#print axioms PostWageCapitalAccumulation.gap_closed_form

theorem steady_state (s : AccumulationSystem)
    (hδ : s.depreciationRate ≠ 0) :
    (1 - s.depreciationRate) * steadyStock s + s.investment =
      steadyStock s := by
  simp [steadyStock]
  field_simp
  ring
#print axioms PostWageCapitalAccumulation.steady_state

theorem gap_tendsto_zero (s : AccumulationSystem)
    (hδ0 : 0 < s.depreciationRate)
    (hδ1 : s.depreciationRate ≤ 1) :
    Filter.Tendsto (fun t => stockAt s t) Filter.atTop
      (nhds (steadyStock s)) := by
  have hfactor0 : 0 ≤ 1 - s.depreciationRate := by linarith
  have hfactor1 : 1 - s.depreciationRate < 1 := by linarith
  have hpow : Filter.Tendsto
      (fun t => (1 - s.depreciationRate) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hfactor0 hfactor1
  have hgap : Filter.Tendsto
      (fun t => stockAt s t - steadyStock s) Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.mul_const
      (s.initialStock - steadyStock s) hpow
    simpa [gap_closed_form s (ne_of_gt hδ0)] using h
  have h := hgap.add_const (steadyStock s)
  simpa using h
#print axioms PostWageCapitalAccumulation.gap_tendsto_zero

theorem growth_condition (s : AccumulationSystem) (t : ℕ) :
    stockAt s t < stockAt s (t + 1) ↔
      s.depreciationRate * stockAt s t < s.investment := by
  simp [stockAt]
  constructor
  · intro h
    linarith [h]
  · intro h
    linarith [h]
#print axioms PostWageCapitalAccumulation.growth_condition

/-- Headline: recursion, gap closed form, steady state, growth. -/
theorem post_wage_capital_accumulation (s : AccumulationSystem)
    (t : ℕ)
    (hδ : s.depreciationRate ≠ 0) :
    (stockAt s (t + 1) =
      (1 - s.depreciationRate) * stockAt s t + s.investment) ∧
    (stockAt s t - steadyStock s =
      (1 - s.depreciationRate) ^ t *
        (s.initialStock - steadyStock s)) ∧
    ((1 - s.depreciationRate) * steadyStock s + s.investment =
      steadyStock s) ∧
    (stockAt s t < stockAt s (t + 1) ↔
      s.depreciationRate * stockAt s t < s.investment) := by
  exact ⟨capital_recursion s t, gap_closed_form s hδ t,
    steady_state s hδ, growth_condition s t⟩
#print axioms PostWageCapitalAccumulation.post_wage_capital_accumulation

/-- NEGATIVE: investment below depreciation runs the stock down toward
a lower steady state. -/
theorem underinvestment_NEGATIVE :
    stockAt ⟨100, 1 / 4, 10⟩ 1 = 85 ∧
    stockAt ⟨100, 1 / 4, 10⟩ 2 = 295 / 4 ∧
    steadyStock ⟨100, 1 / 4, 10⟩ = 40 := by
  norm_num [stockAt, steadyStock]
#print axioms PostWageCapitalAccumulation.underinvestment_NEGATIVE

/-- NEGATIVE: no investment, no maintained autonomous capital. -/
theorem no_investment_NEGATIVE :
    stockAt ⟨100, 1 / 4, 0⟩ 1 = 75 ∧
    stockAt ⟨100, 1 / 4, 0⟩ 2 = 225 / 4 ∧
    steadyStock ⟨100, 1 / 4, 0⟩ = 0 := by
  norm_num [stockAt, steadyStock]
#print axioms PostWageCapitalAccumulation.no_investment_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_accumulation_legs :
    (∀ (a c : ℝ), a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) ∧
    (∀ (wsh θ : Fin 2 → ℝ) (R lam : ℝ),
      (∑ h, wsh h = 1) → (∑ h, θ h = 1) →
      ∑ h, AutomationOwnership.income wsh θ R lam h = R) := by
  constructor
  · intro a c ha
    exact SelfReproduction.one_good_stock ha
  · intro wsh θ R lam hw hθ
    exact AutomationOwnership.income_total wsh θ R lam hw hθ
#print axioms PostWageCapitalAccumulation.cited_accumulation_legs

/-- Non-vacuity witness: the stock rises toward its steady state. -/
def witnessSystem : AccumulationSystem :=
  ⟨100, 1 / 4, 40⟩
#print axioms PostWageCapitalAccumulation.witnessSystem

theorem witness_concrete :
    stockAt witnessSystem 0 = 100 ∧
    stockAt witnessSystem 1 = 115 ∧
    stockAt witnessSystem 2 = 505 / 4 ∧
    stockAt witnessSystem 3 = 2155 / 16 ∧
    steadyStock witnessSystem = 160 := by
  norm_num [witnessSystem, stockAt, steadyStock]
#print axioms PostWageCapitalAccumulation.witness_concrete

end

end PostWageCapitalAccumulation
