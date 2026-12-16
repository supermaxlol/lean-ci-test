/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CRRAPrecaution
import EndogenousMoney
import ReserveChoice

/-!
# Endogenous liquidity demand (Stage 1378)

Roadmap 1367--1416, Stage 1378: why households and firms demand liquid balances and
transaction services. The landed base has money held in equilibrium and taxed by money
growth (`EndogenousMoney.balances_anti`, `young_balances`, `own_money`), precautionary
saving under risk (`CRRAPrecaution.precautionary`), and worst-case reserve coverage
(`ReserveChoice.covers_iff`). What it does not derive is liquidity demand itself from
the reasons an agent holds it: payments settle before income arrives, unexpected
outflows must be met without a forced sale or failed payment, and holding balances is
not free -- here the cost is not interest forgone but the productive return forgone by
keeping wealth liquid instead of in ownership of productive assets, plus erosion of the
balance's value. This stage derives that demand: being short is costly, holding is
costly, and the balance held is where the two costs meet, not full coverage of need.

A `LiquidityEconomy` has `householdTransactions` (spending settled per period),
`firmPayments` (wages and inputs due before revenue -- working-capital float),
household income and firm revenue scales, `settlementLag` (fraction of the period funds
are tied up), `serviceEfficiency` of payment technology, `shockProbability` and
`shockExposure` (unexpected outflow size), `shortagePenalty` rate, `opportunityCost`
rate of holding balances, and `transactionFee` per unit of transaction services.

Need decomposes into the two classical motives, exact. Transactions need for volume
`T` is `settlementLag * T / serviceEfficiency` (settlement float, reduced by better
technology). Precautionary need is `shockProbability * shockExposure`, the expected
shock, deliberately not the worst case: the landed reserve result says no finite
reserve substitutes for capacity against the largest claim on every path, so expected
and worst-case coverage are kept apart. Against need `N`, holding `m` costs
`opportunityCost * m` plus `(shortagePenalty / 2) * (N - m) ^ 2` expected shortage
cost, quadratic so small shortfalls are cheap and large ones disproportionately
expensive. The quadratic form makes the optimum and every threshold exact algebra; no
claim is made that it is the empirically correct shortage cost.

**Results.**

* `need_decomposition`: household and firm need each split exactly into transactions need
  plus the common precautionary need, both positive under positive primitives, and the
  firm--household need gap is `settlementLag * (firmPayments - householdTransactions)
  / serviceEfficiency`.
* `optimal_balance`: total cost completes the square around
  `m* = N - opportunityCost / shortagePenalty`, the unique global minimiser, with
  minimised cost `opportunityCost * N - opportunityCost ^ 2 / (2 * shortagePenalty)` and
  marginal shortage penalty avoided equal to the opportunity cost at the optimum.
* `demand_positivity_and_gap`: demand is strictly below need in both sectors, the
  uncovered gap is exactly `opportunityCost / shortagePenalty` each, demand is positive
  exactly when `opportunityCost < shortagePenalty * N`, aggregate demand is total need
  less twice the gap. Partial coverage is the optimum.
* `comparative_statics`: demand rises with transaction volume, firm payments, settlement
  lag, shock probability, shock exposure and shortage penalty; falls with opportunity
  cost (by `Δ / shortagePenalty`) and with better payment technology. Exact magnitudes
  where the form allows.
* `transactions_constraint`: balances at the transactions need settle exactly the volume,
  balances below it cap settleable volume below it (cash-in-advance read backwards);
  velocity times balances is volume, so lower demand at fixed volume is higher velocity.
* `transaction_services`: services used are `T / serviceEfficiency`, spending is fee times
  that; better technology reduces services, spending and balances together (substitutes);
  doubling efficiency halves transactions need, cuts demand by half the old transactions
  need and minimised cost by `opportunityCost * transactionsNeed / 2`, pricing adoption.
* `precautionary_coverage`: precautionary need is below worst-case exposure when the shock
  is not certain; coverage at demand is `demand / shockExposure`; full coverage exactly
  when need less the gap reaches the exposure.
* `aggregate_and_supply`: aggregate demand is the sector sum, aggregate velocity times
  aggregate demand is total volume, supply above demand leaves positive excess, and
  holding excess above demand raises cost by `(shortagePenalty / 2) * excess ^ 2`.
* `household_firm_asymmetry`: the firm--household demand gap equals the need gap (the
  common uncovered gap cancels); liquidity ratios are in `(0, 1)` when demand is positive
  and below the income/revenue scale. Working capital is the same demand at larger volume.
* `need_is_not_demand_NEGATIVE` (NEGATIVE): holding full need costs strictly more than the
  optimum by `opportunityCost ^ 2 / (2 * shortagePenalty)`; when opportunity cost reaches
  `shortagePenalty * N`, zero balances minimise cost over nonnegative holdings despite
  positive need. Need does not imply demand.
* `technology_does_not_eliminate_NEGATIVE` (NEGATIVE): at every finite efficiency demand
  stays above `precautionaryNeed - opportunityCost / shortagePenalty`, and is positive at
  every finite efficiency when the precautionary motive exceeds the gap.
* `optimal_balances_do_not_fully_insure_NEGATIVE` (NEGATIVE): when need is at most the
  worst-case exposure, optimal demand is strictly below it, coverage below one, uncovered
  shortfall positive. Optimal liquidity is partial insurance.
* `fee_does_not_move_demand_NEGATIVE` (NEGATIVE): demand at any transaction fee is
  identical in this model; cheaper services alone release no balances, only more
  efficient services do. A proved limit of the model.
* `cited_liquidity_legs`: landed legs cited whole -- `EndogenousMoney.balances_anti`,
  `young_balances`, `own_money`, `ReserveChoice.covers_iff`, `best_worst_case`,
  `CRRAPrecaution.precautionary`.
* `witness_concrete`: non-vacuity at numbers (household transactions `40`, firm payments
  `60`, lag `1 / 2`, efficiency `1`, shock probability `1 / 5`, exposure `50`, penalty
  `2`, opportunity cost `2`, fee `1 / 20`): needs `30` and `40`, demands `29` and `39`,
  aggregate `68`, minimised costs `59` and `79`, coverage `29 / 50` and `39 / 50`,
  doubling efficiency cutting household demand to `19` and cost to `39`.

**Supplied:** transaction and payment volumes, income and revenue scales, settlement lag,
payment-technology efficiency, shock probability and exposure, the quadratic shortage-cost
form and its penalty rate, the opportunity cost rate, and the transaction fee.
**Derived:** the transactions/precautionary decomposition of need, the optimal balance and
its uniqueness, minimised cost, the marginal condition, partial coverage and the exact
uncovered gap, the positivity threshold, every comparative static, the cash-in-advance
reading of the transactions need, velocity, transaction-service use and spending, the
adoption saving and threshold, precautionary coverage, aggregate demand and the cost of
excess supply, the household--firm asymmetry, and all four NEGATIVEs.

**Built on.** `EndogenousMoney` (`balances_anti`, `young_balances`, `own_money`: balances
held in equilibrium and taxed by money growth), `CRRAPrecaution` (`precautionary`: risk
raises saving above unit risk aversion), `ReserveChoice` (`covers_iff`, `best_worst_case`:
worst-case coverage needs capacity, not reserves). Every cited statement is used as proved
there, not re-derived. Neighbouring stages are being drafted in parallel and are
prose-cited only; nothing is imported from them.

**Status: PARTIAL.** The scalar two-sector liquidity economy is complete as stated: one
need decomposition, one quadratic shortage cost, one opportunity cost, exact optimum and
comparative statics. Not yet joined: a general-equilibrium price of liquidity (the
opportunity cost is supplied, not solved from the return on productive ownership or from
money growth as in the landed monetary stage), heterogeneous agents with a distribution of
volumes and exposures, inventory-theoretic lot sizing with fixed conversion costs (the
square-root rule), credit lines and overdrafts as substitutes for balances, bank deposits
and inside money, interest-bearing or ownership-linked liquid assets, dynamic buffer-stock
behaviour with income risk over time, and any join to the landed general equilibrium.

**Not claimed.** No claim that the quadratic shortage cost, the expected-shock
precautionary need or the settlement-lag float describe any real household, firm or
payment system; no optimal money supply, payment-technology or reserve policy (the
NEGATIVEs are sign and threshold statements inside the model); no claim that the fee
irrelevance or the partial-insurance result survive richer models with credit or
lot-sizing; and no number about any real economy's money demand, velocity or liquidity
ratio. -/

noncomputable section

namespace EndogenousLiquidityDemand

/-- A scalar two-sector liquidity economy: household transaction volume, firm payment volume, household income,
firm revenue, settlement lag, payment-service efficiency, shock probability, shock exposure, shortage
penalty rate, opportunity cost rate of holding balances, and the fee per unit of transaction services. Each
field on its own line with its own type. -/
structure LiquidityEconomy where
  householdTransactions : ℝ
  firmPayments : ℝ
  householdIncome : ℝ
  firmRevenue : ℝ
  settlementLag : ℝ
  serviceEfficiency : ℝ
  shockProbability : ℝ
  shockExposure : ℝ
  shortagePenalty : ℝ
  opportunityCost : ℝ
  transactionFee : ℝ

#print axioms EndogenousLiquidityDemand.LiquidityEconomy

/-- Transactions need for volume `T`: float tied up in settlement, `settlementLag * T / serviceEfficiency`.
Better payment technology settles the same volume with smaller balances. -/
noncomputable def transactionsNeed (e : LiquidityEconomy) (T : ℝ) : ℝ := e.settlementLag * T / e.serviceEfficiency

#print axioms EndogenousLiquidityDemand.transactionsNeed

/-- Precautionary need: the expected unexpected outflow, `shockProbability * shockExposure`. Deliberately the
expected shock, not the worst case. -/
noncomputable def precautionaryNeed (e : LiquidityEconomy) : ℝ := e.shockProbability * e.shockExposure

#print axioms EndogenousLiquidityDemand.precautionaryNeed

/-- Household total need: transactions need on household spending plus the precautionary need. -/
noncomputable def householdNeed (e : LiquidityEconomy) : ℝ := transactionsNeed e e.householdTransactions + precautionaryNeed e

#print axioms EndogenousLiquidityDemand.householdNeed

/-- Firm total need: transactions need on firm payments (wages and inputs due before revenue) plus the
precautionary need. The firm's working-capital requirement. -/
noncomputable def firmNeed (e : LiquidityEconomy) : ℝ := transactionsNeed e e.firmPayments + precautionaryNeed e

#print axioms EndogenousLiquidityDemand.firmNeed

/-- Optimal balance against need `N`: need less the uncovered gap `opportunityCost / shortagePenalty` at which
the marginal shortage penalty avoided equals the opportunity cost of holding. -/
noncomputable def optimalBalance (e : LiquidityEconomy) (N : ℝ) : ℝ := N - e.opportunityCost / e.shortagePenalty

#print axioms EndogenousLiquidityDemand.optimalBalance

/-- Household liquidity demand: the optimal balance against household need.
Household liquidity demand: the optimal balance against household need. -/
noncomputable def householdDemand (e : LiquidityEconomy) : ℝ := optimalBalance e (householdNeed e)

#print axioms EndogenousLiquidityDemand.householdDemand

/-- Firm liquidity demand: the optimal balance against firm need.
Firm liquidity demand: the optimal balance against firm need. -/
noncomputable def firmDemand (e : LiquidityEconomy) : ℝ := optimalBalance e (firmNeed e)

#print axioms EndogenousLiquidityDemand.firmDemand

/-- Aggregate liquidity demand: household plus firm demand. -/
noncomputable def aggregateDemand (e : LiquidityEconomy) : ℝ := householdDemand e + firmDemand e

#print axioms EndogenousLiquidityDemand.aggregateDemand

/-- Holding cost of balance `m`: the productive return forgone by keeping wealth liquid.
Holding cost of balance `m`: the productive return forgone by keeping wealth liquid. -/
noncomputable def holdingCost (e : LiquidityEconomy) (m : ℝ) : ℝ := e.opportunityCost * m

#print axioms EndogenousLiquidityDemand.holdingCost

/-- Shortage cost of holding `m` against need `N`: quadratic in the shortfall, so small shortfalls are cheap and
large ones disproportionately expensive. -/
noncomputable def shortageCost (e : LiquidityEconomy) (N : ℝ) (m : ℝ) : ℝ := e.shortagePenalty / 2 * (N - m) ^ 2

#print axioms EndogenousLiquidityDemand.shortageCost

/-- Total cost of holding `m` against need `N`: holding cost plus shortage cost. Liquidity demand minimises
this. -/
noncomputable def totalCost (e : LiquidityEconomy) (N : ℝ) (m : ℝ) : ℝ := holdingCost e m + shortageCost e N m

#print axioms EndogenousLiquidityDemand.totalCost

/-- Minimised total cost against need `N`: total cost at the optimal balance.
Minimised total cost against need `N`: total cost at the optimal balance. -/
noncomputable def optimalCost (e : LiquidityEconomy) (N : ℝ) : ℝ := totalCost e N (optimalBalance e N)

#print axioms EndogenousLiquidityDemand.optimalCost

/-- Transaction services used to settle volume `T`: `T / serviceEfficiency`.
Transaction services used to settle volume `T`: `T / serviceEfficiency`. -/
noncomputable def serviceUse (e : LiquidityEconomy) (T : ℝ) : ℝ := T / e.serviceEfficiency

#print axioms EndogenousLiquidityDemand.serviceUse

/-- Spending on transaction services for volume `T`: the fee times services used.
Spending on transaction services for volume `T`: the fee times services used. -/
noncomputable def serviceSpending (e : LiquidityEconomy) (T : ℝ) : ℝ := e.transactionFee * serviceUse e T

#print axioms EndogenousLiquidityDemand.serviceSpending

/-- Largest transaction volume settleable with balance `m`: the transactions need read backwards.
Largest transaction volume settleable with balance `m`: the transactions need read backwards. -/
noncomputable def maxTransactions (e : LiquidityEconomy) (m : ℝ) : ℝ := e.serviceEfficiency * m / e.settlementLag

#print axioms EndogenousLiquidityDemand.maxTransactions

/-- Velocity of balances `m` settling volume `T`: `T / m`. -/
noncomputable def velocity (T : ℝ) (m : ℝ) : ℝ := T / m

#print axioms EndogenousLiquidityDemand.velocity

/-- Liquidity ratio of balance `m` to an income or revenue scale.
Liquidity ratio of balance `m` to an income or revenue scale. -/
noncomputable def liquidityRatio (m : ℝ) (scale : ℝ) : ℝ := m / scale

#print axioms EndogenousLiquidityDemand.liquidityRatio

/-- Coverage of the worst-case shock exposure by balance `m`.
Coverage of the worst-case shock exposure by balance `m`. -/
noncomputable def coverageRatio (e : LiquidityEconomy) (m : ℝ) : ℝ := m / e.shockExposure

#print axioms EndogenousLiquidityDemand.coverageRatio

/-- Excess of a liquid supply over the demand it is compared with.
Excess of a liquid supply over the demand it is compared with. -/
noncomputable def excessBalances (supply : ℝ) (demand : ℝ) : ℝ := supply - demand

#print axioms EndogenousLiquidityDemand.excessBalances

/-- **The need decomposition.** Household and firm need each split exactly into transactions need plus the
common precautionary need, both are positive when volumes, lag, efficiency, probability and exposure are,
and the firm--household need gap is exactly the lag times the payment-volume gap over efficiency. The two
motives are additive and the precautionary motive is common to both sectors; only payment volume
distinguishes them here. -/
theorem need_decomposition {e : LiquidityEconomy} (hTh : 0 < e.householdTransactions)
    (hTf : 0 < e.firmPayments) (hlag : 0 < e.settlementLag) (hA : 0 < e.serviceEfficiency)
    (hp : 0 < e.shockProbability) (hX : 0 < e.shockExposure) : householdNeed e
        = transactionsNeed e e.householdTransactions + precautionaryNeed e ∧ firmNeed e
        = transactionsNeed e e.firmPayments + precautionaryNeed e ∧
    0 < transactionsNeed e e.householdTransactions ∧ 0 < transactionsNeed e e.firmPayments ∧
    0 < precautionaryNeed e ∧ 0 < householdNeed e ∧ 0 < firmNeed e ∧
    firmNeed e - householdNeed e = e.settlementLag * (e.firmPayments - e.householdTransactions)
          / e.serviceEfficiency := by
  have hAne : e.serviceEfficiency ≠ 0 := ne_of_gt hA
  have hprec : 0 < precautionaryNeed e := by
    unfold precautionaryNeed
    exact mul_pos hp hX
  have hth : 0 < transactionsNeed e e.householdTransactions := by
    unfold transactionsNeed
    exact div_pos (mul_pos hlag hTh) hA
  have htf : 0 < transactionsNeed e e.firmPayments := by
    unfold transactionsNeed
    exact div_pos (mul_pos hlag hTf) hA
  refine ⟨rfl, rfl, hth, htf, hprec, ?_, ?_, ?_⟩
  · unfold householdNeed
    linarith
  · unfold firmNeed
    linarith
  · unfold firmNeed householdNeed transactionsNeed
    field_simp
    ring

#print axioms EndogenousLiquidityDemand.need_decomposition

/-- **The optimal balance.** Total cost completes the square around `m* = N - opportunityCost /
shortagePenalty`, so `m*` is the unique global minimiser of the cost of holding liquidity against need `N`,
the minimised cost is `opportunityCost * N - opportunityCost ^ 2 / (2 * shortagePenalty)`, and at the
optimum the marginal shortage penalty avoided equals the opportunity cost exactly. Liquidity demand is
derived from the two costs meeting, not supplied. -/
theorem optimal_balance {e : LiquidityEconomy} (hk : 0 < e.shortagePenalty) (N : ℝ) :
    (∀ m : ℝ, totalCost e N m = (e.opportunityCost * N - e.opportunityCost ^ 2
            / (2 * e.shortagePenalty)) + e.shortagePenalty / 2 * (m - optimalBalance e N) ^ 2) ∧
    optimalCost e N = e.opportunityCost * N - e.opportunityCost ^ 2 / (2 * e.shortagePenalty) ∧
    (∀ m : ℝ, optimalCost e N ≤ totalCost e N m) ∧ (∀ m : ℝ, m ≠ optimalBalance e N →
      optimalCost e N < totalCost e N m) ∧ e.shortagePenalty * (N - optimalBalance e N)
      = e.opportunityCost := by
  have hkne : e.shortagePenalty ≠ 0 := ne_of_gt hk
  have hsquare : ∀ m : ℝ, totalCost e N m = (e.opportunityCost * N - e.opportunityCost ^ 2
            / (2 * e.shortagePenalty)) + e.shortagePenalty / 2
          * (m - optimalBalance e N) ^ 2 := by
    intro m
    unfold totalCost holdingCost shortageCost optimalBalance
    field_simp
    ring
  refine ⟨hsquare, ?_, ?_, ?_, ?_⟩
  · unfold optimalCost
    rw [hsquare (optimalBalance e N)]
    simp
  · intro m
    unfold optimalCost
    rw [hsquare m, hsquare (optimalBalance e N)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hnn : 0 ≤ e.shortagePenalty / 2 * (m - optimalBalance e N) ^ 2 := by
      apply mul_nonneg _ (sq_nonneg _)
      linarith
    linarith
  · intro m hm
    unfold optimalCost
    rw [hsquare m, hsquare (optimalBalance e N)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hpos : 0 < e.shortagePenalty / 2 * (m - optimalBalance e N) ^ 2 := by
      apply mul_pos _ _
      · linarith
      · exact sq_pos_of_ne_zero (sub_ne_zero.mpr hm)
    linarith
  · unfold optimalBalance
    field_simp
    ring

#print axioms EndogenousLiquidityDemand.optimal_balance

/-- **Partial coverage and the positivity threshold.** With positive opportunity cost and penalty, household and
firm demand are each strictly below need, the uncovered gap is exactly `opportunityCost / shortagePenalty`
in each sector, demand against need `N` is positive exactly when `opportunityCost < shortagePenalty * N`,
and aggregate demand is total need less twice the gap. Holding less than the need is the optimum: the last
unit of coverage costs more in forgone return than it saves in expected shortage. -/
theorem demand_positivity_and_gap {e : LiquidityEconomy} (hr : 0 < e.opportunityCost)
    (hk : 0 < e.shortagePenalty) : householdDemand e < householdNeed e ∧
    firmDemand e < firmNeed e ∧ householdNeed e - householdDemand e
      = e.opportunityCost / e.shortagePenalty ∧ firmNeed e - firmDemand e
      = e.opportunityCost / e.shortagePenalty ∧ (∀ N : ℝ, 0 < optimalBalance e N
      ↔ e.opportunityCost < e.shortagePenalty * N) ∧ aggregateDemand e
      = householdNeed e + firmNeed e - 2 * (e.opportunityCost / e.shortagePenalty) := by
  have hgap : 0 < e.opportunityCost / e.shortagePenalty := div_pos hr hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold householdDemand optimalBalance
    linarith
  · unfold firmDemand optimalBalance
    linarith
  · unfold householdDemand optimalBalance
    ring
  · unfold firmDemand optimalBalance
    ring
  · intro N
    unfold optimalBalance
    constructor
    · intro h
      have h1 : e.opportunityCost / e.shortagePenalty < N := by
        linarith
      have h2 := (div_lt_iff₀ hk).mp h1
      rw [mul_comm e.shortagePenalty N]
      exact h2
    · intro h
      have h1 : e.opportunityCost / e.shortagePenalty < N := by
        rw [div_lt_iff₀ hk, mul_comm N e.shortagePenalty]
        exact h
      linarith
  · unfold aggregateDemand householdDemand firmDemand optimalBalance
    ring

#print axioms EndogenousLiquidityDemand.demand_positivity_and_gap

/-- **Comparative statics of liquidity demand.** Demand rises with household transaction volume and with firm
payment volume, each by `settlementLag * Δ / serviceEfficiency` for an increase of `Δ`; rises with the
settlement lag, with shock probability and with shock exposure; falls by `Δ / shortagePenalty` when the
opportunity cost rises by `Δ`; rises when the shortage penalty rises; and falls when payment technology
improves. The classical determinants of money demand -- scale, settlement friction, uncertainty, opportunity
cost, penalty for illiquidity, payment technology -- each move demand with the derived sign and, where the
form allows, the exact magnitude. -/
theorem comparative_statics {e : LiquidityEconomy} (hTh : 0 < e.householdTransactions)
    (hTf : 0 < e.firmPayments) (hlag : 0 < e.settlementLag) (hA : 0 < e.serviceEfficiency)
    (hr : 0 < e.opportunityCost) (hk : 0 < e.shortagePenalty) : (∀ Δ : ℝ, 0 < Δ →
      householdDemand { e with householdTransactions := e.householdTransactions + Δ }
        = householdDemand e + e.settlementLag * Δ / e.serviceEfficiency) ∧ (∀ Δ : ℝ, 0 < Δ →
      firmDemand { e with firmPayments := e.firmPayments + Δ } = firmDemand e
          + e.settlementLag * Δ / e.serviceEfficiency) ∧ (∀ Δ : ℝ, 0 < Δ → householdDemand
          { e with settlementLag := e.settlementLag + Δ } = householdDemand e
          + Δ * e.householdTransactions / e.serviceEfficiency ∧ firmDemand
          { e with settlementLag := e.settlementLag + Δ } = firmDemand e
          + Δ * e.firmPayments / e.serviceEfficiency) ∧ (∀ Δ : ℝ, 0 < Δ → householdDemand
          { e with shockProbability := e.shockProbability + Δ }
        = householdDemand e + Δ * e.shockExposure ∧ firmDemand { e with shockProbability
              := e.shockProbability + Δ } = firmDemand e + Δ * e.shockExposure) ∧
    (∀ Δ : ℝ, 0 < Δ → householdDemand { e with shockExposure := e.shockExposure + Δ }
        = householdDemand e + e.shockProbability * Δ ∧ firmDemand
          { e with shockExposure := e.shockExposure + Δ }
        = firmDemand e + e.shockProbability * Δ) ∧ (∀ Δ : ℝ, 0 < Δ → householdDemand
          { e with opportunityCost := e.opportunityCost + Δ }
        = householdDemand e - Δ / e.shortagePenalty ∧ firmDemand { e with opportunityCost
              := e.opportunityCost + Δ } = firmDemand e - Δ / e.shortagePenalty) ∧
    (∀ k₂ : ℝ, e.shortagePenalty < k₂ → householdDemand e < householdDemand
            { e with shortagePenalty := k₂ } ∧ firmDemand e
        < firmDemand { e with shortagePenalty := k₂ }) ∧ (∀ A₂ : ℝ, e.serviceEfficiency < A₂ →
      householdDemand { e with serviceEfficiency := A₂ } < householdDemand e ∧
      firmDemand { e with serviceEfficiency := A₂ } < firmDemand e) := by
  have hAne : e.serviceEfficiency ≠ 0 := ne_of_gt hA
  have hkne : e.shortagePenalty ≠ 0 := ne_of_gt hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ _hΔ
    show e.settlementLag * (e.householdTransactions + Δ) / e.serviceEfficiency
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
      = (e.settlementLag * e.householdTransactions / e.serviceEfficiency
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
        + e.settlementLag * Δ / e.serviceEfficiency
    field_simp
    ring
  · intro Δ _hΔ
    show e.settlementLag * (e.firmPayments + Δ) / e.serviceEfficiency
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
      = (e.settlementLag * e.firmPayments / e.serviceEfficiency
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
        + e.settlementLag * Δ / e.serviceEfficiency
    field_simp
    ring
  · intro Δ _hΔ
    constructor
    · show (e.settlementLag + Δ) * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
        = (e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          + Δ * e.householdTransactions / e.serviceEfficiency
      field_simp
      ring
    · show (e.settlementLag + Δ) * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
        = (e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          + Δ * e.firmPayments / e.serviceEfficiency
      field_simp
      ring
  · intro Δ _hΔ
    constructor
    · show e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + (e.shockProbability + Δ) * e.shockExposure - e.opportunityCost / e.shortagePenalty
        = (e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          + Δ * e.shockExposure
      ring
    · show e.settlementLag * e.firmPayments / e.serviceEfficiency
          + (e.shockProbability + Δ) * e.shockExposure - e.opportunityCost / e.shortagePenalty
        = (e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          + Δ * e.shockExposure
      ring
  · intro Δ _hΔ
    constructor
    · show e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * (e.shockExposure + Δ) - e.opportunityCost / e.shortagePenalty
        = (e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          + e.shockProbability * Δ
      ring
    · show e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * (e.shockExposure + Δ) - e.opportunityCost / e.shortagePenalty
        = (e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          + e.shockProbability * Δ
      ring
  · intro Δ _hΔ
    constructor
    · show e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - (e.opportunityCost + Δ) / e.shortagePenalty
        = (e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          - Δ / e.shortagePenalty
      field_simp
      ring
    · show e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - (e.opportunityCost + Δ) / e.shortagePenalty
        = (e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
          - Δ / e.shortagePenalty
      field_simp
      ring
  · intro k₂ hk₂
    have hk₂pos : 0 < k₂ := lt_trans hk hk₂
    have hgap : e.opportunityCost / k₂ < e.opportunityCost / e.shortagePenalty := by
      rw [div_lt_div_iff₀ hk₂pos hk]
      nlinarith [mul_lt_mul_of_pos_left hk₂ hr]
    constructor
    · show e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
        < e.settlementLag * e.householdTransactions / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / k₂
      linarith
    · show e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
        < e.settlementLag * e.firmPayments / e.serviceEfficiency
          + e.shockProbability * e.shockExposure - e.opportunityCost / k₂
      linarith
  · intro A₂ hA₂
    have hA₂pos : 0 < A₂ := lt_trans hA hA₂
    have hth : e.settlementLag * e.householdTransactions / A₂
        < e.settlementLag * e.householdTransactions / e.serviceEfficiency := by
      rw [div_lt_div_iff₀ hA₂pos hA]
      nlinarith [mul_lt_mul_of_pos_left hA₂ (mul_pos hlag hTh)]
    have htf : e.settlementLag * e.firmPayments / A₂ < e.settlementLag * e.firmPayments
          / e.serviceEfficiency := by
      rw [div_lt_div_iff₀ hA₂pos hA]
      nlinarith [mul_lt_mul_of_pos_left hA₂ (mul_pos hlag hTf)]
    constructor
    · show e.settlementLag * e.householdTransactions / A₂ + e.shockProbability * e.shockExposure
          - e.opportunityCost / e.shortagePenalty < e.settlementLag * e.householdTransactions
            / e.serviceEfficiency + e.shockProbability * e.shockExposure
          - e.opportunityCost / e.shortagePenalty
      linarith
    · show e.settlementLag * e.firmPayments / A₂ + e.shockProbability * e.shockExposure
          - e.opportunityCost / e.shortagePenalty < e.settlementLag * e.firmPayments
            / e.serviceEfficiency + e.shockProbability * e.shockExposure
          - e.opportunityCost / e.shortagePenalty
      linarith

#print axioms EndogenousLiquidityDemand.comparative_statics

/-- **The transactions constraint and velocity.** Balances equal to the transactions need settle exactly the
volume; balances at or above the transactions need are exactly those that can settle it, and balances below
it cap settleable volume strictly below the volume to be settled -- the cash-in-advance constraint is the
transactions need read backwards. Velocity times balances is volume identically, and at fixed volume lower
balances mean strictly higher velocity: velocity is an outcome of demand, not a constant of nature. -/
theorem transactions_constraint {e : LiquidityEconomy} (hlag : 0 < e.settlementLag)
    (hA : 0 < e.serviceEfficiency) : (∀ T : ℝ, maxTransactions e (transactionsNeed e T) = T) ∧
    (∀ T : ℝ, ∀ m : ℝ, transactionsNeed e T ≤ m ↔ T ≤ maxTransactions e m) ∧
    (∀ T : ℝ, ∀ m : ℝ, m < transactionsNeed e T → maxTransactions e m < T) ∧
    (∀ T : ℝ, ∀ m : ℝ, m ≠ 0 → velocity T m * m = T) ∧
    (∀ T : ℝ, ∀ m₁ : ℝ, ∀ m₂ : ℝ, 0 < T → 0 < m₁ → m₁ < m₂ → velocity T m₂ < velocity T m₁) := by
  have hlagne : e.settlementLag ≠ 0 := ne_of_gt hlag
  have hAne : e.serviceEfficiency ≠ 0 := ne_of_gt hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T
    unfold maxTransactions transactionsNeed
    field_simp
  · intro T m
    unfold maxTransactions transactionsNeed
    rw [div_le_iff₀ hA, le_div_iff₀ hlag]
    constructor
    · intro h
      nlinarith [h]
    · intro h
      nlinarith [h]
  · intro T m hm
    unfold maxTransactions
    unfold transactionsNeed at hm
    rw [div_lt_iff₀ hlag]
    have h1 : m * e.serviceEfficiency < e.settlementLag * T := (lt_div_iff₀ hA).mp hm
    nlinarith [h1]
  · intro T m hm
    unfold velocity
    field_simp
  · intro T m₁ m₂ hT hm₁ hm
    have hm₂ : 0 < m₂ := lt_trans hm₁ hm
    unfold velocity
    rw [div_lt_div_iff₀ hm₂ hm₁]
    nlinarith [mul_lt_mul_of_pos_left hm hT]

#print axioms EndogenousLiquidityDemand.transactions_constraint

/-- **Transaction services.** Services used to settle volume `T` are `T / serviceEfficiency` and spending on
them is the fee times that. Better payment technology reduces services used, service spending and balances
demanded together -- balances and payment technology are substitutes, and services are demanded because they
release balances. A higher fee raises service spending proportionally at fixed volume and efficiency.
Doubling efficiency halves the transactions need, cuts household demand by exactly half the old transactions
need, and cuts minimised household cost by `opportunityCost * transactionsNeed / 2`; adoption at a given
cost is worthwhile exactly when that cost is below the saving, so the value of transaction services is
priced by the opportunity cost of the balances they release. -/
theorem transaction_services {e : LiquidityEconomy} (hTh : 0 < e.householdTransactions)
    (hlag : 0 < e.settlementLag) (hA : 0 < e.serviceEfficiency) (hfee : 0 < e.transactionFee)
    (_hr : 0 < e.opportunityCost) (hk : 0 < e.shortagePenalty) :
    (∀ T : ℝ, serviceUse e T = T / e.serviceEfficiency ∧ serviceSpending e T
        = e.transactionFee * T / e.serviceEfficiency) ∧
    (∀ T : ℝ, ∀ A₂ : ℝ, 0 < T → e.serviceEfficiency < A₂ →
      serviceUse { e with serviceEfficiency := A₂ } T < serviceUse e T ∧
      serviceSpending { e with serviceEfficiency := A₂ } T < serviceSpending e T ∧
      householdDemand { e with serviceEfficiency := A₂ } < householdDemand e) ∧
    (∀ T : ℝ, ∀ Δ : ℝ, 0 < T → 0 < Δ → serviceSpending { e with transactionFee := e.transactionFee + Δ } T
        = serviceSpending e T + Δ * T / e.serviceEfficiency ∧ serviceUse
          { e with transactionFee := e.transactionFee + Δ } T = serviceUse e T) ∧
    transactionsNeed { e with serviceEfficiency := 2 * e.serviceEfficiency } e.householdTransactions
      = transactionsNeed e e.householdTransactions / 2 ∧
    householdDemand { e with serviceEfficiency := 2 * e.serviceEfficiency } = householdDemand e
        - transactionsNeed e e.householdTransactions / 2 ∧
    optimalCost { e with serviceEfficiency := 2 * e.serviceEfficiency }
        (householdNeed { e with serviceEfficiency := 2 * e.serviceEfficiency })
      = optimalCost e (householdNeed e) - e.opportunityCost
          * transactionsNeed e e.householdTransactions / 2 ∧ (∀ adoptionCost : ℝ,
      adoptionCost < e.opportunityCost * transactionsNeed e e.householdTransactions / 2
        ↔ adoptionCost + optimalCost { e with serviceEfficiency := 2 * e.serviceEfficiency }
              (householdNeed { e with serviceEfficiency := 2 * e.serviceEfficiency })
            < optimalCost e (householdNeed e)) := by
  have hAne : e.serviceEfficiency ≠ 0 := ne_of_gt hA
  have hkne : e.shortagePenalty ≠ 0 := ne_of_gt hk
  have hneed2 : householdNeed { e with serviceEfficiency := 2 * e.serviceEfficiency }
      = householdNeed e - transactionsNeed e e.householdTransactions / 2 := by
    show e.settlementLag * e.householdTransactions / (2 * e.serviceEfficiency)
        + e.shockProbability * e.shockExposure = (e.settlementLag * e.householdTransactions
          / e.serviceEfficiency + e.shockProbability * e.shockExposure)
        - (e.settlementLag * e.householdTransactions / e.serviceEfficiency) / 2
    field_simp
    ring
  have hcost : optimalCost { e with serviceEfficiency := 2 * e.serviceEfficiency }
        (householdNeed { e with serviceEfficiency := 2 * e.serviceEfficiency })
      = optimalCost e (householdNeed e) - e.opportunityCost
          * transactionsNeed e e.householdTransactions / 2 := by
    have h1 := (optimal_balance (e := { e with serviceEfficiency := 2 * e.serviceEfficiency }) hk
      (householdNeed { e with serviceEfficiency := 2 * e.serviceEfficiency })).2.1
    have h2 := (optimal_balance (e := e) hk (householdNeed e)).2.1
    show optimalCost { e with serviceEfficiency := 2 * e.serviceEfficiency }
          (householdNeed { e with serviceEfficiency := 2 * e.serviceEfficiency })
        = optimalCost e (householdNeed e) - e.opportunityCost
            * (e.settlementLag * e.householdTransactions / e.serviceEfficiency) / 2
    rw [h1, h2, hneed2]
    show e.opportunityCost * (householdNeed e
            - e.settlementLag * e.householdTransactions / e.serviceEfficiency / 2)
        - e.opportunityCost ^ 2 / (2 * e.shortagePenalty) = (e.opportunityCost * householdNeed e
          - e.opportunityCost ^ 2 / (2 * e.shortagePenalty)) - e.opportunityCost
          * (e.settlementLag * e.householdTransactions / e.serviceEfficiency) / 2
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, hcost, ?_⟩
  · intro T
    constructor
    · rfl
    · unfold serviceSpending serviceUse
      field_simp
  · intro T A₂ hT hA₂
    have hA₂pos : 0 < A₂ := lt_trans hA hA₂
    have huse : T / A₂ < T / e.serviceEfficiency := by
      rw [div_lt_div_iff₀ hA₂pos hA]
      nlinarith [mul_lt_mul_of_pos_left hA₂ hT]
    refine ⟨?_, ?_, ?_⟩
    · show T / A₂ < T / e.serviceEfficiency
      exact huse
    · show e.transactionFee * (T / A₂) < e.transactionFee * (T / e.serviceEfficiency)
      exact mul_lt_mul_of_pos_left huse hfee
    · have hth : e.settlementLag * e.householdTransactions / A₂
          < e.settlementLag * e.householdTransactions / e.serviceEfficiency := by
        rw [div_lt_div_iff₀ hA₂pos hA]
        nlinarith [mul_lt_mul_of_pos_left hA₂ (mul_pos hlag hTh)]
      show e.settlementLag * e.householdTransactions / A₂ + e.shockProbability * e.shockExposure
            - e.opportunityCost / e.shortagePenalty < e.settlementLag * e.householdTransactions
              / e.serviceEfficiency + e.shockProbability * e.shockExposure
            - e.opportunityCost / e.shortagePenalty
      linarith
  · intro T Δ _hT _hΔ
    constructor
    · show (e.transactionFee + Δ) * (T / e.serviceEfficiency)
        = e.transactionFee * (T / e.serviceEfficiency) + Δ * T / e.serviceEfficiency
      field_simp
    · rfl
  · show e.settlementLag * e.householdTransactions / (2 * e.serviceEfficiency)
      = (e.settlementLag * e.householdTransactions / e.serviceEfficiency) / 2
    field_simp
  · show e.settlementLag * e.householdTransactions / (2 * e.serviceEfficiency)
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
      = (e.settlementLag * e.householdTransactions / e.serviceEfficiency
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
        - (e.settlementLag * e.householdTransactions / e.serviceEfficiency) / 2
    field_simp
    ring
  · intro adoptionCost
    rw [hcost]
    constructor
    · intro h
      linarith
    · intro h
      linarith

#print axioms EndogenousLiquidityDemand.transaction_services

/-- **Precautionary coverage.** The precautionary need is strictly below the worst-case exposure when the shock
is not certain, coverage of the worst shock at any balance is the balance over the exposure, and full
coverage at optimal demand holds exactly when need less the uncovered gap reaches the exposure. Provisioning
for the expected shock and insuring the worst shock are different objects with different price tags, and the
optimum buys the first, not automatically the second. -/
theorem precautionary_coverage {e : LiquidityEconomy} (_hp0 : 0 < e.shockProbability)
    (hp1 : e.shockProbability < 1) (hX : 0 < e.shockExposure) (_hk : 0 < e.shortagePenalty) :
    precautionaryNeed e < e.shockExposure ∧ (∀ m : ℝ, coverageRatio e m = m / e.shockExposure) ∧
    (∀ N : ℝ, e.shockExposure ≤ optimalBalance e N ↔ e.shockExposure
          + e.opportunityCost / e.shortagePenalty ≤ N) ∧
    (∀ N : ℝ, coverageRatio e (optimalBalance e N) = 1 ↔ optimalBalance e N = e.shockExposure) ∧
    (∀ m : ℝ, m < e.shockExposure → coverageRatio e m < 1) := by
  have hXne : e.shockExposure ≠ 0 := ne_of_gt hX
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold precautionaryNeed
    nlinarith [mul_lt_mul_of_pos_right hp1 hX]
  · intro m
    rfl
  · intro N
    unfold optimalBalance
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · intro N
    unfold coverageRatio
    rw [div_eq_one_iff_eq hXne]
  · intro m hm
    unfold coverageRatio
    rw [div_lt_one hX]
    exact hm

#print axioms EndogenousLiquidityDemand.precautionary_coverage

/-- **Aggregate demand and excess supply.** Aggregate demand is the sum of sector demands, aggregate velocity
times aggregate demand is total transaction volume, a supply equal to aggregate demand leaves zero excess,
supply above demand leaves positive excess, and forcing a sector to hold a balance above its demand raises
its cost by exactly `(shortagePenalty / 2) * excess ^ 2`. Creating liquid supply does not create liquidity
demand; balances beyond what the two costs justify are a holding cost in search of a service. -/
theorem aggregate_and_supply {e : LiquidityEconomy} (hk : 0 < e.shortagePenalty) :
    aggregateDemand e = householdDemand e + firmDemand e ∧ (aggregateDemand e ≠ 0 →
      velocity (e.householdTransactions + e.firmPayments) (aggregateDemand e)
        * aggregateDemand e = e.householdTransactions + e.firmPayments) ∧
    excessBalances (aggregateDemand e) (aggregateDemand e) = 0 ∧
    (∀ supply : ℝ, aggregateDemand e < supply → 0 < excessBalances supply (aggregateDemand e)) ∧
    (∀ N : ℝ, ∀ excess : ℝ, totalCost e N (optimalBalance e N + excess) = optimalCost e N
          + e.shortagePenalty / 2 * excess ^ 2) ∧ (∀ N : ℝ, ∀ excess : ℝ, excess ≠ 0 →
      optimalCost e N < totalCost e N (optimalBalance e N + excess)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    unfold velocity
    field_simp
  · unfold excessBalances
    ring
  · intro supply hsupply
    unfold excessBalances
    linarith
  · intro N excess
    have hsquare := (optimal_balance (e := e) hk N).1 (optimalBalance e N + excess)
    have hcost := (optimal_balance (e := e) hk N).2.1
    rw [hsquare, hcost]
    have h1 : optimalBalance e N + excess - optimalBalance e N = excess := by
      ring
    rw [h1]
  · intro N excess hexcess
    have h1 : optimalBalance e N + excess ≠ optimalBalance e N := by
      intro h
      apply hexcess
      linarith [h]
    exact (optimal_balance (e := e) hk N).2.2.2.1 (optimalBalance e N + excess) h1

#print axioms EndogenousLiquidityDemand.aggregate_and_supply

/-- **Household--firm asymmetry.** The firm--household demand gap equals the need gap exactly, because the
uncovered gap is common to both sectors and cancels: the sector with the larger payment volume demands more
liquidity by `settlementLag * (firmPayments - householdTransactions) / serviceEfficiency`, and firms demand
strictly more exactly when their payments exceed household transactions. Each sector's liquidity ratio is
positive and below one when its demand is positive and below its income or revenue scale. Working capital is
not a separate theory from household money demand here; it is the same demand at a larger payment volume. -/
theorem household_firm_asymmetry {e : LiquidityEconomy} (hlag : 0 < e.settlementLag)
    (hA : 0 < e.serviceEfficiency) : firmDemand e - householdDemand e = e.settlementLag
          * (e.firmPayments - e.householdTransactions) / e.serviceEfficiency ∧
    (e.householdTransactions < e.firmPayments → householdDemand e < firmDemand e) ∧
    (e.firmPayments < e.householdTransactions → firmDemand e < householdDemand e) ∧
    (0 < householdDemand e → householdDemand e < e.householdIncome →
      0 < liquidityRatio (householdDemand e) e.householdIncome ∧
      liquidityRatio (householdDemand e) e.householdIncome < 1) ∧
    (0 < firmDemand e → firmDemand e < e.firmRevenue → 0 < liquidityRatio (firmDemand e) e.firmRevenue ∧
      liquidityRatio (firmDemand e) e.firmRevenue < 1) := by
  have hAne : e.serviceEfficiency ≠ 0 := ne_of_gt hA
  have hgap : firmDemand e - householdDemand e = e.settlementLag
          * (e.firmPayments - e.householdTransactions) / e.serviceEfficiency := by
    show (e.settlementLag * e.firmPayments / e.serviceEfficiency
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
      - (e.settlementLag * e.householdTransactions / e.serviceEfficiency
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty)
      = e.settlementLag * (e.firmPayments - e.householdTransactions) / e.serviceEfficiency
    field_simp
    ring
  refine ⟨hgap, ?_, ?_, ?_, ?_⟩
  · intro hvol
    have hpos : 0 < e.settlementLag * (e.firmPayments - e.householdTransactions)
        / e.serviceEfficiency := div_pos (mul_pos hlag (sub_pos.mpr hvol)) hA
    linarith [hgap, hpos]
  · intro hvol
    have hneg : e.settlementLag * (e.firmPayments - e.householdTransactions) / e.serviceEfficiency < 0 := by
      apply div_neg_of_neg_of_pos _ hA
      exact mul_neg_of_pos_of_neg hlag (sub_neg.mpr hvol)
    linarith [hgap, hneg]
  · intro hpos hlt
    have hscale : 0 < e.householdIncome := lt_trans hpos hlt
    constructor
    · unfold liquidityRatio
      exact div_pos hpos hscale
    · unfold liquidityRatio
      rw [div_lt_one hscale]
      exact hlt
  · intro hpos hlt
    have hscale : 0 < e.firmRevenue := lt_trans hpos hlt
    constructor
    · unfold liquidityRatio
      exact div_pos hpos hscale
    · unfold liquidityRatio
      rw [div_lt_one hscale]
      exact hlt

#print axioms EndogenousLiquidityDemand.household_firm_asymmetry

/-- **NEGATIVE: need is not demand.** Holding the full need costs strictly more than the optimum, by exactly
`opportunityCost ^ 2 / (2 * shortagePenalty)`, in both sectors. And when the opportunity cost reaches
`shortagePenalty * N`, formula demand is nonpositive and zero balances minimise cost over every nonnegative
holding, despite a positive need: an agent can rationally hold nothing and eat the shortage cost. Liquidity
demand is a choice at a price, not a physical requirement, and no argument from need alone establishes that
balances will be held. -/
theorem need_is_not_demand_NEGATIVE {e : LiquidityEconomy} (hr : 0 < e.opportunityCost)
    (hk : 0 < e.shortagePenalty) : totalCost e (householdNeed e) (householdNeed e)
      = optimalCost e (householdNeed e) + e.opportunityCost ^ 2 / (2 * e.shortagePenalty) ∧
    totalCost e (firmNeed e) (firmNeed e) = optimalCost e (firmNeed e)
        + e.opportunityCost ^ 2 / (2 * e.shortagePenalty) ∧ optimalCost e (householdNeed e)
      < totalCost e (householdNeed e) (householdNeed e) ∧
    (∀ N : ℝ, 0 < N → e.shortagePenalty * N ≤ e.opportunityCost → optimalBalance e N ≤ 0 ∧
      ∀ m : ℝ, 0 ≤ m → totalCost e N 0 ≤ totalCost e N m) := by
  have hpen : 0 < e.opportunityCost ^ 2 / (2 * e.shortagePenalty) :=
    div_pos (sq_pos_of_ne_zero (ne_of_gt hr)) (by linarith)
  have hkne : e.shortagePenalty ≠ 0 := ne_of_gt hk
  have hfull : ∀ N : ℝ, totalCost e N N
      = optimalCost e N + e.opportunityCost ^ 2 / (2 * e.shortagePenalty) := by
    intro N
    have hsquare := (optimal_balance (e := e) hk N).1 N
    have hcost := (optimal_balance (e := e) hk N).2.1
    rw [hsquare, hcost]
    unfold optimalBalance
    field_simp
    ring
  refine ⟨hfull (householdNeed e), hfull (firmNeed e), ?_, ?_⟩
  · rw [hfull (householdNeed e)]
    linarith
  · intro N _hN hcorner
    constructor
    · unfold optimalBalance
      have h1 : e.opportunityCost / e.shortagePenalty ≥ N := by
        rw [ge_iff_le, le_div_iff₀ hk]
        nlinarith [hcorner]
      linarith
    · intro m hm
      have hsquare := (optimal_balance (e := e) hk N).1
      rw [hsquare m, hsquare 0]
      have hgap : N ≤ e.opportunityCost / e.shortagePenalty := by
        rw [le_div_iff₀ hk]
        nlinarith [hcorner]
      have hdiff : (0 - optimalBalance e N) ≤ (m - optimalBalance e N) := by
        linarith
      have hnonneg : 0 ≤ (0 - optimalBalance e N) := by
        unfold optimalBalance
        linarith
      have hsq : (0 - optimalBalance e N) ^ 2 ≤ (m - optimalBalance e N) ^ 2 := sq_le_sq' (by linarith) hdiff
      nlinarith [hsq, hk]

#print axioms EndogenousLiquidityDemand.need_is_not_demand_NEGATIVE

/-- **NEGATIVE: payment technology does not eliminate liquidity demand.** At every finite service efficiency,
household demand stays strictly above `precautionaryNeed - opportunityCost / shortagePenalty`, and when the
precautionary motive alone exceeds the uncovered gap, demand is positive at every finite efficiency however
good payments become. Technology shrinks the transactions motive towards zero; it does nothing to the
precautionary motive, so a cashless payment system is not a liquidity-free economy. -/
theorem technology_does_not_eliminate_NEGATIVE {e : LiquidityEconomy}
    (hTh : 0 < e.householdTransactions) (hlag : 0 < e.settlementLag) : (∀ A₂ : ℝ, 0 < A₂ →
      precautionaryNeed e - e.opportunityCost / e.shortagePenalty
        < householdDemand { e with serviceEfficiency := A₂ }) ∧
    (e.opportunityCost / e.shortagePenalty < precautionaryNeed e → ∀ A₂ : ℝ, 0 < A₂ →
        0 < householdDemand { e with serviceEfficiency := A₂ }) := by
  constructor
  · intro A₂ hA₂
    have hpos : 0 < e.settlementLag * e.householdTransactions / A₂ := div_pos (mul_pos hlag hTh) hA₂
    show e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
        < e.settlementLag * e.householdTransactions / A₂ + e.shockProbability * e.shockExposure
          - e.opportunityCost / e.shortagePenalty
    linarith
  · intro hprec A₂ hA₂
    have hpos : 0 < e.settlementLag * e.householdTransactions / A₂ := div_pos (mul_pos hlag hTh) hA₂
    show 0 < e.settlementLag * e.householdTransactions / A₂
        + e.shockProbability * e.shockExposure - e.opportunityCost / e.shortagePenalty
    unfold precautionaryNeed at hprec
    linarith

#print axioms EndogenousLiquidityDemand.technology_does_not_eliminate_NEGATIVE

/-- **NEGATIVE: optimal balances do not fully insure.** When total need is at most the worst-case shock exposure
-- the usual case, since the precautionary part is an expected shock -- optimal demand is strictly below the
exposure, coverage is strictly below one, and the uncovered worst-case shortfall is strictly positive, in
each sector. Optimal liquidity is partial insurance bought at the opportunity-cost price; full insurance is
a different, more expensive object, and the optimum must not be read as claiming it. -/
theorem optimal_balances_do_not_fully_insure_NEGATIVE {e : LiquidityEconomy}
    (hr : 0 < e.opportunityCost) (hk : 0 < e.shortagePenalty) (hX : 0 < e.shockExposure) :
    (householdNeed e ≤ e.shockExposure → householdDemand e < e.shockExposure ∧
      coverageRatio e (householdDemand e) < 1 ∧ 0 < e.shockExposure - householdDemand e) ∧
    (firmNeed e ≤ e.shockExposure → firmDemand e < e.shockExposure ∧
      coverageRatio e (firmDemand e) < 1 ∧ 0 < e.shockExposure - firmDemand e) := by
  have hgap : 0 < e.opportunityCost / e.shortagePenalty := div_pos hr hk
  constructor
  · intro hneed
    have hlt : householdDemand e < e.shockExposure := by
      unfold householdDemand optimalBalance
      linarith
    refine ⟨hlt, ?_, by linarith⟩
    unfold coverageRatio
    rw [div_lt_one hX]
    exact hlt
  · intro hneed
    have hlt : firmDemand e < e.shockExposure := by
      unfold firmDemand optimalBalance
      linarith
    refine ⟨hlt, ?_, by linarith⟩
    unfold coverageRatio
    rw [div_lt_one hX]
    exact hlt

#print axioms EndogenousLiquidityDemand.optimal_balances_do_not_fully_insure_NEGATIVE

/-- **NEGATIVE: the transaction fee does not move balance demand in this model.** Demand at any fee is identical
in both sectors, because the fee prices services used, which are set by volume and efficiency, while
balances are set by need against opportunity cost. Cheaper transaction services alone release no balances
here; only more efficient services do. This is a proved limit of the model, stated so it is not mistaken for
a claim about real payment markets, where fees and efficiency usually move together. -/
theorem fee_does_not_move_demand_NEGATIVE {e : LiquidityEconomy} : ∀ fee : ℝ,
      householdDemand { e with transactionFee := fee } = householdDemand e ∧
      firmDemand { e with transactionFee := fee } = firmDemand e ∧
      aggregateDemand { e with transactionFee := fee } = aggregateDemand e := by
  intro fee
  refine ⟨rfl, rfl, rfl⟩

#print axioms EndogenousLiquidityDemand.fee_does_not_move_demand_NEGATIVE

/-- **The landed liquidity legs, cited whole.** `EndogenousMoney.balances_anti`: real balances strictly fall as
money growth rises -- the opportunity-cost channel in landed form, matching the fall of demand in the
opportunity cost here. `young_balances` and `own_money`: the young hold the whole money stock and it is
worth its return when old. `ReserveChoice.covers_iff` and `best_worst_case`: covering every claims path
needs capacity at least the largest claim, whatever the reserve -- worst-case coverage is not what
expected-shock provisioning buys. And `CRRAPrecaution.precautionary`: above unit risk aversion, risk weakly
raises saving, the landed precautionary motive behind the precautionary need here. -/
theorem cited_liquidity_legs : (∀ (γ : ℝ) (β : ℝ) (G : ℝ) (μ : ℝ) (μ' : ℝ)
        (e1 : ℝ) (e2 : ℝ) (m : ℝ) (m' : ℝ) (u : ℝ → ℝ),
      (∀ c : ℝ, 0 < c → HasDerivAt u (c ^ (-γ)) c) →
      0 < γ → 0 < β → 0 < G → -1 < μ → μ < μ' → 0 < e2 → EndogenousMoney.IsEq u β G μ e1 e2 m →
      EndogenousMoney.IsEq u β G μ' e1 e2 m' → m' < m) ∧
    (∀ (M0 : ℝ) (N0 : ℝ) (G : ℝ) (μ : ℝ) (m : ℝ), 0 < M0 → 0 < N0 → 0 < G → -1 < μ → 0 < m →
      ∀ t : ℕ, EndogenousMoney.Mstock M0 μ t / EndogenousMoney.Npop N0 G t
            / EndogenousMoney.price M0 N0 G μ m t = m ∧ EndogenousMoney.Mstock M0 μ t
            / EndogenousMoney.Npop N0 G t / EndogenousMoney.price M0 N0 G μ m (t + 1)
          = EndogenousMoney.ret G μ * m) ∧ (∀ (Lmax : ℝ) (C : ℝ) (T : ℝ), 0 ≤ T → 0 ≤ Lmax →
      (ReserveChoice.covers Lmax C T ↔ Lmax ≤ C)) ∧ (∀ (Lmax : ℝ) (I : ℝ), 0 ≤ Lmax →
      (∀ T : ℝ, 0 ≤ T → ReserveChoice.covers Lmax Lmax T) ∧ (∀ (C : ℝ) (T : ℝ), 0 ≤ T →
        ReserveChoice.covers Lmax C T → I - C ≤ I - Lmax) ∧ (∀ (C : ℝ) (T : ℝ), 0 ≤ T →
        ReserveChoice.covers Lmax C T → I - C = I - Lmax → C = Lmax)) ∧
    (∀ {J : Type*} [Fintype J] {γ : ℝ} {β : ℝ} {R : ℝ} {p : J → ℝ} {ρ : J → ℝ},
      CRRAValueIteration.Hyp γ β R p ρ → CRRAValueIteration.Hyp γ β R p
        (CRRAPrecaution.sure p ρ) → 1 < γ → CRRAVerification.sstar γ β R p
          (CRRAPrecaution.sure p ρ) ≤ CRRAVerification.sstar γ β R p ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γ β G μ μ' e1 e2 m m' u hu hγ hβ hG hμ hμμ he2 h h'
    exact EndogenousMoney.balances_anti (γ := γ) (β := β) (G := G) (μ := μ) (μ' := μ') (e1 := e1) (e2 := e2)
      (m := m) (m' := m') u hu hγ hβ hG hμ hμμ he2 h h'
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact ⟨EndogenousMoney.young_balances (M0 := M0) (N0 := N0) (G := G) (μ := μ) (m := m) hM hN hG hμ hm t,
      EndogenousMoney.own_money (M0 := M0) (N0 := N0) (G := G) (μ := μ) (m := m) hM hN hG hμ hm t⟩
  · intro Lmax C T hT hL
    exact ReserveChoice.covers_iff (Lmax := Lmax) (C := C) (T := T) hT hL
  · intro Lmax I hL
    exact ReserveChoice.best_worst_case (Lmax := Lmax) (I := I) hL
  · intro J _inst γ β R p ρ H Hs hγ
    exact CRRAPrecaution.precautionary (γ := γ) (β := β) (R := R) (p := p) (ρ := ρ) H Hs hγ

#print axioms EndogenousLiquidityDemand.cited_liquidity_legs

/-- The witness economy: household transactions `40`, firm payments `60`, household income `80`, firm revenue
`120`, settlement lag `1 / 2`, service efficiency `1`, shock probability `1 / 5`, shock exposure `50`,
shortage penalty `2`, opportunity cost `2`, transaction fee `1 / 20`. -/
noncomputable def witnessEconomy : LiquidityEconomy where
  householdTransactions := 40
  firmPayments := 60
  householdIncome := 80
  firmRevenue := 120
  settlementLag := 1 / 2
  serviceEfficiency := 1
  shockProbability := 1 / 5
  shockExposure := 50
  shortagePenalty := 2
  opportunityCost := 2
  transactionFee := 1 / 20

#print axioms EndogenousLiquidityDemand.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the witness numbers: transactions needs `20` and `30`,
precautionary need `10`, total needs `30` and `40`, demands `29` and `39` with uncovered gap `1` each,
aggregate demand `68`, minimised costs `59` and `79` against `60` and `80` at full need and `900` and `1600`
at zero balances, service use `40` and `60` costing `2` and `3`, velocities `40 / 29` and `20 / 13`,
worst-shock coverage `29 / 50` and `39 / 50` (partial insurance), liquidity ratios `29 / 80` and `13 / 40`,
doubling efficiency cutting household demand to `19` and minimised household cost to `39` (saving `20`),
opportunity cost raised by `2` cutting household demand to `28`, and a liquid supply of `100` leaving excess
`32` over aggregate demand. The headline positivity hypotheses are discharged at these numbers in the
statement itself. -/
theorem witness_concrete : 0 < witnessEconomy.householdTransactions ∧
    0 < witnessEconomy.firmPayments ∧ 0 < witnessEconomy.settlementLag ∧
    0 < witnessEconomy.serviceEfficiency ∧ 0 < witnessEconomy.shockProbability ∧
    witnessEconomy.shockProbability < 1 ∧ 0 < witnessEconomy.shockExposure ∧
    0 < witnessEconomy.shortagePenalty ∧ 0 < witnessEconomy.opportunityCost ∧
    transactionsNeed witnessEconomy witnessEconomy.householdTransactions = 20 ∧
    transactionsNeed witnessEconomy witnessEconomy.firmPayments = 30 ∧
    precautionaryNeed witnessEconomy = 10 ∧ householdNeed witnessEconomy = 30 ∧
    firmNeed witnessEconomy = 40 ∧ householdDemand witnessEconomy = 29 ∧
    firmDemand witnessEconomy = 39 ∧ householdNeed witnessEconomy
        - householdDemand witnessEconomy = 1 ∧ aggregateDemand witnessEconomy = 68 ∧
    optimalCost witnessEconomy (householdNeed witnessEconomy) = 59 ∧
    optimalCost witnessEconomy (firmNeed witnessEconomy) = 79 ∧
    totalCost witnessEconomy (householdNeed witnessEconomy) (householdNeed witnessEconomy) = 60 ∧
    totalCost witnessEconomy (householdNeed witnessEconomy) 0 = 900 ∧
    totalCost witnessEconomy (firmNeed witnessEconomy) 0 = 1600 ∧ serviceUse witnessEconomy
        witnessEconomy.householdTransactions = 40 ∧
    serviceUse witnessEconomy witnessEconomy.firmPayments = 60 ∧ serviceSpending witnessEconomy
        witnessEconomy.householdTransactions = 2 ∧
    serviceSpending witnessEconomy witnessEconomy.firmPayments = 3 ∧
    velocity witnessEconomy.householdTransactions (householdDemand witnessEconomy) = 40 / 29 ∧
    velocity witnessEconomy.firmPayments (firmDemand witnessEconomy) = 20 / 13 ∧
    coverageRatio witnessEconomy (householdDemand witnessEconomy) = 29 / 50 ∧
    coverageRatio witnessEconomy (firmDemand witnessEconomy) = 39 / 50 ∧
    liquidityRatio (householdDemand witnessEconomy) witnessEconomy.householdIncome = 29 / 80 ∧
    liquidityRatio (firmDemand witnessEconomy) witnessEconomy.firmRevenue = 13 / 40 ∧
    maxTransactions witnessEconomy (transactionsNeed witnessEconomy witnessEconomy.householdTransactions) = 40 ∧
    householdDemand { witnessEconomy with serviceEfficiency := 2 * witnessEconomy.serviceEfficiency } = 19 ∧
    optimalCost { witnessEconomy with serviceEfficiency
          := 2 * witnessEconomy.serviceEfficiency } (householdNeed { witnessEconomy with
          serviceEfficiency := 2 * witnessEconomy.serviceEfficiency }) = 39 ∧
    householdDemand { witnessEconomy with opportunityCost := witnessEconomy.opportunityCost + 2 } = 28 ∧
    excessBalances 100 (aggregateDemand witnessEconomy) = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, transactionsNeed,
      precautionaryNeed, householdNeed, firmNeed, optimalBalance, householdDemand, firmDemand,
      aggregateDemand, holdingCost, shortageCost, totalCost,
      optimalCost, serviceUse, serviceSpending, maxTransactions, velocity, liquidityRatio,
      coverageRatio, excessBalances]

#print axioms EndogenousLiquidityDemand.witness_concrete

end EndogenousLiquidityDemand
