/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousLiquidityDemand

/-!
# Liquidity without employment income (Stage 1440)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1440: derive
household liquidity demand, payments and settlement without wage
dependency. Wages traditionally arrive on a schedule that payments are
timed around; ownership income arrives on its own schedule. This layer
separates solvency over a period from liquidity at a date: a household
can own claims worth more than its payments due and still fail to
settle if the dividend has not landed and the liquid buffer is too
small. The derived objects are the settlement gap, the minimum buffer
that closes it, and the exact condition under which zero-wage settlement
is feasible.

**Results.**

* `settlement_gap_formula`: the gap is payments due less buffer less
  dividends received by the settlement date.
* `settlement_feasible_iff`: settlement is feasible exactly when buffer
  plus received dividends covers payments due.
* `minimum_buffer`: the required buffer is payments due less received
  dividends, and holding exactly that buffer makes the gap zero.
* `buffer_monotone`: a larger buffer never worsens the gap; each extra
  unit of buffer cuts the gap by one unit.
* `liquidity_without_employment_income` (headline): gap formula,
  feasibility equivalence and minimum buffer jointly, at zero wages.
* `solvent_but_illiquid_NEGATIVE` (NEGATIVE): payments due `50`, buffer
  `10`, dividends received by the date `20`, but dividends due later in
  the period `60`. Period income covers payments; the settlement gap is
  still `20`. Solvency is not liquidity.
* `no_buffer_NEGATIVE` (NEGATIVE): payments due `50`, no buffer,
  dividends received `50` only after the date, so received by the date
  is `0` and the gap is the full `50`. Ownership income that arrives
  late settles nothing on time.
* `witness_concrete`: payments due `50`, buffer `20`, dividends
  received `40`, later dividends `10`: gap `-10`, settlement feasible
  with `10` to spare, minimum buffer `10`, at zero wages.

**Supplied:** payments due at the date, the liquid buffer, dividends
received by the date and dividends due later. No payment system,
credit line, overdraft price or dividend calendar is supplied.
**Derived:** the settlement gap, feasibility, the minimum buffer,
buffer monotonicity and both NEGATIVEs.

**Built on.** `FinancingClaims` (Stage 1067), `AutomationOwnership`
(Stage 251), cited as proved there, not re-derived. Stages 1437--1439
are prose-cited only; the drafts are separate.

**Status: PARTIAL.** The one-date settlement arithmetic is complete as
stated. Not yet joined: many dates and dividend calendars, credit and
overdrafts, payment-system netting, buffer choice under uncertainty,
and joint equilibrium (1441).

**Not claimed.** No claim that any household holds these buffers, that
dividends arrive on any stated schedule in fact, or that settlement
systems would fail or succeed. No number about any real household,
bank or payment system.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`EndogenousLiquidityDemand.optimal_balance`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace LiquidityWithoutEmploymentIncome

noncomputable section

/-- One stated zero-wage liquidity system. Each field on its own line
with its own type. -/
structure LiquiditySystem where
  paymentsDue : ℝ
  liquidBuffer : ℝ
  dividendsReceived : ℝ
  dividendsLater : ℝ
#print axioms LiquidityWithoutEmploymentIncome.LiquiditySystem

/-- Settlement gap: payments due less buffer less received dividends. -/
def settlementGap (s : LiquiditySystem) : ℝ :=
  s.paymentsDue - s.liquidBuffer - s.dividendsReceived
#print axioms LiquidityWithoutEmploymentIncome.settlementGap

/-- Minimum buffer that settles exactly at the stated receipts. -/
def requiredBuffer (s : LiquiditySystem) : ℝ :=
  s.paymentsDue - s.dividendsReceived
#print axioms LiquidityWithoutEmploymentIncome.requiredBuffer

/-- Period income: received plus later dividends, at zero wages. -/
def periodIncome (s : LiquiditySystem) : ℝ :=
  s.dividendsReceived + s.dividendsLater
#print axioms LiquidityWithoutEmploymentIncome.periodIncome

theorem settlement_gap_formula (s : LiquiditySystem) :
    settlementGap s =
      s.paymentsDue - s.liquidBuffer - s.dividendsReceived :=
  rfl
#print axioms LiquidityWithoutEmploymentIncome.settlement_gap_formula

theorem settlement_feasible_iff (s : LiquiditySystem) :
    settlementGap s ≤ 0 ↔
      s.paymentsDue ≤ s.liquidBuffer + s.dividendsReceived := by
  simp [settlementGap]
  constructor
  · intro h
    linarith
  · intro h
    linarith
#print axioms LiquidityWithoutEmploymentIncome.settlement_feasible_iff

theorem minimum_buffer (s : LiquiditySystem) :
    settlementGap ⟨s.paymentsDue, requiredBuffer s, s.dividendsReceived,
        s.dividendsLater⟩ = 0 ∧
    (∀ b : ℝ, b < requiredBuffer s →
      0 < settlementGap ⟨s.paymentsDue, b, s.dividendsReceived,
        s.dividendsLater⟩) := by
  constructor
  · simp [settlementGap, requiredBuffer]
  · intro b hb
    simp [settlementGap, requiredBuffer] at hb ⊢
    linarith
#print axioms LiquidityWithoutEmploymentIncome.minimum_buffer

theorem buffer_monotone (s : LiquiditySystem) (extra : ℝ) :
    settlementGap ⟨s.paymentsDue, s.liquidBuffer + extra,
        s.dividendsReceived, s.dividendsLater⟩ =
      settlementGap s - extra := by
  simp [settlementGap]
  ring
#print axioms LiquidityWithoutEmploymentIncome.buffer_monotone

/-- Headline: gap, feasibility and minimum buffer jointly. -/
theorem liquidity_without_employment_income (s : LiquiditySystem) :
    (settlementGap s =
      s.paymentsDue - s.liquidBuffer - s.dividendsReceived) ∧
    (settlementGap s ≤ 0 ↔
      s.paymentsDue ≤ s.liquidBuffer + s.dividendsReceived) ∧
    (requiredBuffer s = s.paymentsDue - s.dividendsReceived) := by
  exact ⟨rfl, settlement_feasible_iff s, rfl⟩
#print axioms LiquidityWithoutEmploymentIncome.liquidity_without_employment_income

/-- NEGATIVE: period income exceeds payments due, yet settlement at
the date fails by the timing gap. -/
theorem solvent_but_illiquid_NEGATIVE :
    periodIncome ⟨50, 10, 20, 60⟩ = 80 ∧
    settlementGap ⟨50, 10, 20, 60⟩ = 20 ∧
    requiredBuffer ⟨50, 10, 20, 60⟩ = 30 := by
  norm_num [periodIncome, settlementGap, requiredBuffer]
#print axioms LiquidityWithoutEmploymentIncome.solvent_but_illiquid_NEGATIVE

/-- NEGATIVE: with no buffer and nothing received by the date, the gap
is the whole payment, whatever arrives later. -/
theorem no_buffer_NEGATIVE :
    settlementGap ⟨50, 0, 0, 50⟩ = 50 ∧
    periodIncome ⟨50, 0, 0, 50⟩ = 50 := by
  norm_num [settlementGap, periodIncome]
#print axioms LiquidityWithoutEmploymentIncome.no_buffer_NEGATIVE


/-- Non-vacuity witness: settlement feasible with room to spare. -/
def witnessSystem : LiquiditySystem :=
  ⟨50, 20, 40, 10⟩
#print axioms LiquidityWithoutEmploymentIncome.witnessSystem

theorem witness_concrete :
    settlementGap witnessSystem = -10 ∧
    requiredBuffer witnessSystem = 10 ∧
    periodIncome witnessSystem = 50 ∧
    settlementGap witnessSystem ≤ 0 := by
  norm_num [witnessSystem, settlementGap, requiredBuffer, periodIncome]
#print axioms LiquidityWithoutEmploymentIncome.witness_concrete

end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `EndogenousLiquidityDemand.optimal_balance`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {e : EndogenousLiquidityDemand.LiquidityEconomy},
  0 < e.shortagePenalty →
    ∀ (N : ℝ),
      (∀ (m : ℝ),
          EndogenousLiquidityDemand.totalCost e N m =
            e.opportunityCost * N - e.opportunityCost ^ 2 / (2 * e.shortagePenalty) +
              e.shortagePenalty / 2 * (m - EndogenousLiquidityDemand.optimalBalance e N) ^ 2) ∧
        EndogenousLiquidityDemand.optimalCost e N =
            e.opportunityCost * N - e.opportunityCost ^ 2 / (2 * e.shortagePenalty) ∧
          (∀ (m : ℝ), EndogenousLiquidityDemand.optimalCost e N ≤ EndogenousLiquidityDemand.totalCost e N m) ∧
            (∀ (m : ℝ),
                m ≠ EndogenousLiquidityDemand.optimalBalance e N →
                  EndogenousLiquidityDemand.optimalCost e N < EndogenousLiquidityDemand.totalCost e N m) ∧
              e.shortagePenalty * (N - EndogenousLiquidityDemand.optimalBalance e N) = e.opportunityCost :=
  @EndogenousLiquidityDemand.optimal_balance
#print axioms LiquidityWithoutEmploymentIncome.headline_bridge

end LiquidityWithoutEmploymentIncome
