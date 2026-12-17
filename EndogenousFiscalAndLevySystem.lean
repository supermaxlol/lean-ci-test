/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TaxRedistribution
import Inheritance
import GovernanceComparison

/-!
# Endogenous fiscal and levy system (Stage 1398)

Roadmap 1367--1416, Milestone 17 (1397--1401), Stage 1398: taxation,
levies, transfers, public budgets and fiscal governance. The landed
base already has the levy pieces separately: a flat levy funding an
equal transfer keeps total income unchanged, shrinks every income gap
by exactly the levy factor and keeps the income order below a unit
rate, and a share of the levy funds common infrastructure with
transfers plus infrastructure spending exactly the levy
(`TaxRedistribution.post_total`, `post_gap`, `post_rank`,
`infrastructure_budget`, Stage 1087); an estate levy shared equally
moves every share toward the equal share at an exact geometric rate,
keeps the total share at one, and a zero levy leaves shares unchanged
forever (`Inheritance.levy_closed`, `levy_total`,
`no_levy_persists`, Stage 1086); and a mixed pro-rata and equal payout
rule pays exactly the total with a floor for every holder
(`GovernanceComparison.mix_total`, `mix_floor`, Stage 1088). What no
landed stage joins is the fiscal question in one economy: at what levy
rate does an endogenous base fund a public budget of transfers,
infrastructure and upkeep, how do compliance and collection costs
change the rate that actually balances the budget, how does the rate
adjust to close a deficit, what reserve absorbs the deficit it cannot
close, who bears the levy above an exemption, and where are the
boundaries -- deficit beyond reserve, base erosion, unfunded transfer
commitments, a zero base -- at which the fiscal system fails? This
stage builds that join.

The restricted layer is one economy with one levy base and one public
budget. Gross levy revenue is the rate times the base; collected
revenue scales it by compliance; net revenue scales collected revenue
by one minus the collection-cost rate. Spending is transfers plus
infrastructure plus public upkeep; the budget balance is net revenue
less spending; the reserve next period is the reserve plus the balance,
with no interest term anywhere. Two incomes above an exemption show
levy incidence; a surcharge on a second base, a spending cap as a share
of output, a shock and a base-erosion rate complete the layer.

**Results.**

* `levy_revenue_threshold`: gross revenue covers a spending need
  exactly when the levy rate is at least the required rate, spending
  over base, at a positive base; revenue is monotone in rate and in
  base at non-negative values; the required rate exactly raises the
  need.
* `budget_balance_identity`: the balance is net revenue less transfers,
  infrastructure and upkeep; the budget is balanced exactly when net
  revenue equals spending, in surplus exactly when it exceeds it and
  in deficit exactly when it falls short; spending components sum to
  total spending.
* `endogenous_rate_adjustment`: raising the rate by a deficit over the
  base raises gross revenue by exactly that deficit at a positive
  base, so the adjusted rate exactly funds the spending need; cutting
  the rate by a surplus over the base returns exactly that surplus;
  the adjustment is zero exactly when the budget already balances.
* `reserve_dynamics`: the next reserve is non-negative exactly when
  the deficit is within the reserve; the reserve target is reached
  exactly when the balance covers the target gap; two periods of
  balance add exactly; a shock within reserve plus balance leaves the
  next reserve non-negative after absorption.
* `progressive_levy_incidence`: income at or below the exemption pays
  no levy; income above it pays the rate times the excess; the levy
  due is monotone in income at a non-negative rate; for two incomes
  above the exemption the post-levy gap is one minus the rate times
  the pre-levy gap.
* `transfers_and_redistribution`: net positions of the two households,
  transfer received less levy due, sum to total transfers to them less
  total levy due from them; a household receiving more than its levy
  due is a net recipient and one receiving less is a net contributor;
  transfers funded within net revenue leave the other spending
  components to be funded from the remainder exactly.
* `compliance_and_collection`: net revenue is one minus the
  collection-cost rate, times compliance, times rate, times base; net
  revenue is positive exactly when all four factors are positive in
  the stated sense; higher compliance raises net revenue and higher
  collection cost lowers it, at non-negative values.
* `fiscal_stabilisation`: a spending increase lowers the balance by
  exactly that increase and a levy-rate increase raises it by exactly
  the rate increase times the base, through net revenue at full
  compliance and zero collection cost as the stated special case; a
  shock within reserve plus a positive balance is absorbed.
* `levy_base_erosion`: at an erosion rate the eroded base raises
  revenue short of the uneroded revenue by exactly rate times erosion
  times base; revenue still covers spending exactly when the rate
  covers spending over the eroded base; full erosion raises nothing
  at any rate.
* `intertemporal_budget`: reserve after two periods is the reserve
  plus both balances, with no interest term; solvency over the two
  periods is exactly cumulative balance at least minus the reserve;
  equal balances accumulate to twice the balance.
* `fiscal_governance_cap`: spending within the cap share of output is
  exactly the stated bound; a levy rate within a maximum rate raises
  at most the maximum rate times the base at a non-negative base;
  spending at the cap funded by revenue at the cap rate leaves a
  non-negative balance exactly when the cap rate times base covers
  the cap share of output.
* `endogenous_fiscal_and_levy_system` (headline): the required rate
  funds the spending need, net revenue covering spending gives a
  non-negative balance, the deficit adjustment exactly closes the gap,
  a deficit within the reserve keeps the next reserve non-negative,
  income below the exemption pays nothing, and spending within the cap
  respects the governance bound.
* `deficit_beyond_reserve_NEGATIVE` (NEGATIVE): net revenue `120`
  against spending `180` is a deficit of `60`; a reserve of `40` falls
  to `-20`. A reserve sized below the deficit does not stabilise.
* `base_erosion_NEGATIVE` (NEGATIVE): rate `1 / 10` on base `2000`
  raises `200`; the rate rises to `3 / 20` but the base erodes to
  `1000`, raising only `150`. A higher rate on a sufficiently eroded
  base raises less -- arithmetic, with no behavioural claim.
* `unfunded_transfer_NEGATIVE` (NEGATIVE): a transfer commitment of
  `260` against net revenue `162` and reserve `90` exceeds both
  together by `8`; paying it drives the reserve negative.
* `zero_base_NEGATIVE` (NEGATIVE): at a zero levy base every rate
  raises exactly zero, so positive spending is unfunded at every rate;
  the required-rate formula has no finite solution there.
* `cited_fiscal_legs_beside_headline`: landed legs cited whole -- levy-funded
  transfers, gap shrinkage, rank preservation and infrastructure
  budget (Stage 1087), estate-levy convergence rate, total and zero
  levy (Stage 1086), mixed payout total and floor (Stage 1088).
* `witness_concrete`: base `2000`, rate `1 / 10`, gross revenue `200`;
  compliance `9 / 10`, collected `180`; collection-cost rate `1 / 10`,
  net revenue `162`; transfers `80`, infrastructure `50`, upkeep `20`,
  spending `150`, balance `12`; reserve `100`, next reserve `112`,
  target `160`, target gap `60`; incomes `500` and `200`, exemption
  `100`, levies due `40` and `10`, post-levy incomes `460` and `190`,
  gap `270`; surcharge base `400`, surcharge rate `1 / 20`, surcharge
  revenue `20`, total gross revenue `220`; output `5000`, cap rate
  `1 / 20`, spending cap `250`; shock `80`; erosion rate `1 / 4`,
  eroded base `1500`, eroded revenue `150`; minimum reserve `50`;
  transfer commitment `80`.

**Supplied:** levy base, levy rate, transfers, infrastructure
spending, public upkeep, reserve stock and target, two incomes,
exemption, surcharge base and rate, output, spending-cap rate,
compliance rate, collection-cost rate, shock, base-erosion rate,
minimum reserve, transfer commitment.
**Derived:** gross, collected and net revenue, total spending, budget
balance, required rate and deficit adjustment, next reserve and target
gap, levy due and post-levy incomes, net positions, eroded revenue and
shortfall, two-period solvency, cap bounds, and all four NEGATIVEs.

**Built on.** `TaxRedistribution` (Stage 1087), `Inheritance` (1086),
`GovernanceComparison` (1088), cited as proved there, not re-derived.
Neighbouring Milestone 17 stages 1397 and 1399--1401 are prose-cited
only, not imported.


**Composition OPEN.** The imported legs in `cited_fiscal_legs_beside_headline` are stated beside
the headline and are not used in its proof. Joining those legs into
the headline at shared objects is OPEN. The headline stands as a
PARTIAL result on its own stated objects only.

**Status: PARTIAL.** The fiscal arithmetic is complete as stated for
one base, one budget and two incomes. Not yet joined: endogenous base
response to the rate beyond the supplied erosion parameter, optimal
levy design and deadweight loss, many heterogeneous households and
general-equilibrium incidence, fiscal voting and constitutional rules,
debt dynamics of any kind, externalities and common resources (Stage
1399), ecological stocks (1400), intergenerational fiscal incidence
(1401), the collective-investment decisions this budget funds (1397),
join to landed GE.

**Not claimed.** The erosion NEGATIVE is arithmetic at supplied
numbers, not a behavioural revenue curve; compliance and collection
rates are supplied, not measured; a balanced budget here is an
accounting identity, not a welfare or legitimacy claim for any levy;
no number about any real economy, tax system or population.
-/

namespace EndogenousFiscalAndLevySystem

noncomputable section

/-- One economy with one levy base, one public budget and two incomes.
Each field on its own line with its own type. -/
structure FiscalSystem where
  taxBase : ℝ
  levyRate : ℝ
  transfers : ℝ
  infrastructureSpending : ℝ
  publicUpkeep : ℝ
  reserveStock : ℝ
  reserveTarget : ℝ
  income1 : ℝ
  income2 : ℝ
  exemption : ℝ
  surchargeBase : ℝ
  surchargeRate : ℝ
  output : ℝ
  spendingCapRate : ℝ
  complianceRate : ℝ
  collectionCostRate : ℝ
  shockSize : ℝ
  baseErosionRate : ℝ
  minimumReserve : ℝ
  transferCommitment : ℝ

#print axioms EndogenousFiscalAndLevySystem.FiscalSystem

/-- Gross levy revenue: rate times base. -/
def levyRevenueOf (rate : ℝ) (base : ℝ) : ℝ :=
  rate * base

#print axioms EndogenousFiscalAndLevySystem.levyRevenueOf

/-- Collected revenue: compliance times gross revenue. -/
def collectedOf (compliance : ℝ) (rate : ℝ) (base : ℝ) : ℝ :=
  compliance * (rate * base)

#print axioms EndogenousFiscalAndLevySystem.collectedOf

/-- Net revenue: collected revenue less the collection-cost share. -/
def netRevenueOf (compliance : ℝ) (collectionCost : ℝ) (rate : ℝ)
    (base : ℝ) : ℝ :=
  (1 - collectionCost) * (compliance * (rate * base))

#print axioms EndogenousFiscalAndLevySystem.netRevenueOf

/-- Total public spending: transfers, infrastructure and upkeep. -/
def spendingOf (transfers : ℝ) (infrastructure : ℝ)
    (upkeep : ℝ) : ℝ :=
  transfers + infrastructure + upkeep

#print axioms EndogenousFiscalAndLevySystem.spendingOf

/-- Budget balance: revenue less spending. -/
def budgetBalanceOf (revenue : ℝ) (spending : ℝ) : ℝ :=
  revenue - spending

#print axioms EndogenousFiscalAndLevySystem.budgetBalanceOf

/-- Levy due from one income above the exemption, floored at zero
excess. -/
def levyDueOf (rate : ℝ) (exemption : ℝ) (income : ℝ) : ℝ :=
  rate * max (income - exemption) 0

#print axioms EndogenousFiscalAndLevySystem.levyDueOf

/-- Post-levy income: income less levy due. -/
def postLevyOf (rate : ℝ) (exemption : ℝ) (income : ℝ) : ℝ :=
  income - levyDueOf rate exemption income

#print axioms EndogenousFiscalAndLevySystem.postLevyOf

/-- Required levy rate to raise a spending need from a base. -/
def requiredRateOf (spending : ℝ) (base : ℝ) : ℝ :=
  spending / base

#print axioms EndogenousFiscalAndLevySystem.requiredRateOf

/-- The system's gross levy revenue. -/
def levyRevenue (c : FiscalSystem) : ℝ :=
  levyRevenueOf c.levyRate c.taxBase

#print axioms EndogenousFiscalAndLevySystem.levyRevenue

/-- The system's net revenue after compliance and collection cost. -/
def netRevenue (c : FiscalSystem) : ℝ :=
  netRevenueOf c.complianceRate c.collectionCostRate c.levyRate c.taxBase

#print axioms EndogenousFiscalAndLevySystem.netRevenue

/-- The system's total public spending. -/
def totalSpending (c : FiscalSystem) : ℝ :=
  spendingOf c.transfers c.infrastructureSpending c.publicUpkeep

#print axioms EndogenousFiscalAndLevySystem.totalSpending

/-- The system's budget balance: net revenue less spending. -/
def budgetBalance (c : FiscalSystem) : ℝ :=
  budgetBalanceOf (netRevenue c) (totalSpending c)

#print axioms EndogenousFiscalAndLevySystem.budgetBalance

/-- Surcharge revenue on the second base. -/
def surchargeRevenue (c : FiscalSystem) : ℝ :=
  levyRevenueOf c.surchargeRate c.surchargeBase

#print axioms EndogenousFiscalAndLevySystem.surchargeRevenue

/-- Total gross revenue: levy plus surcharge. -/
def totalGrossRevenue (c : FiscalSystem) : ℝ :=
  levyRevenue c + surchargeRevenue c

#print axioms EndogenousFiscalAndLevySystem.totalGrossRevenue

/-- Next reserve: reserve plus balance, with no interest term. -/
def reserveNext (c : FiscalSystem) : ℝ :=
  c.reserveStock + budgetBalance c

#print axioms EndogenousFiscalAndLevySystem.reserveNext

/-- The concrete witness system. -/
def witnessSystem : FiscalSystem where
  taxBase := 2000
  levyRate := 1 / 10
  transfers := 80
  infrastructureSpending := 50
  publicUpkeep := 20
  reserveStock := 100
  reserveTarget := 160
  income1 := 500
  income2 := 200
  exemption := 100
  surchargeBase := 400
  surchargeRate := 1 / 20
  output := 5000
  spendingCapRate := 1 / 20
  complianceRate := 9 / 10
  collectionCostRate := 1 / 10
  shockSize := 80
  baseErosionRate := 1 / 4
  minimumReserve := 50
  transferCommitment := 80

#print axioms EndogenousFiscalAndLevySystem.witnessSystem


/-- **Levy revenue threshold.** Gross revenue covers a spending need
exactly when the rate is at least the required rate at a positive
base; the required rate exactly raises the need; revenue is monotone
in rate and in base at non-negative values. -/
theorem levy_revenue_threshold (c : FiscalSystem) :
    (∀ spending : ℝ, 0 < c.taxBase →
      (spending ≤ levyRevenueOf c.levyRate c.taxBase ↔
        requiredRateOf spending c.taxBase ≤ c.levyRate)) ∧
    (∀ spending : ℝ, c.taxBase ≠ 0 →
      levyRevenueOf (requiredRateOf spending c.taxBase) c.taxBase =
        spending) ∧
    (∀ rate₁ : ℝ, ∀ rate₂ : ℝ, rate₁ ≤ rate₂ → 0 ≤ c.taxBase →
      levyRevenueOf rate₁ c.taxBase ≤ levyRevenueOf rate₂ c.taxBase) ∧
    (∀ base₁ : ℝ, ∀ base₂ : ℝ, base₁ ≤ base₂ → 0 ≤ c.levyRate →
      levyRevenueOf c.levyRate base₁ ≤ levyRevenueOf c.levyRate base₂) ∧
    (levyRevenue c = c.levyRate * c.taxBase) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro spending hbase
    unfold levyRevenueOf requiredRateOf
    rw [div_le_iff₀ hbase]
  · intro spending hbase
    unfold levyRevenueOf requiredRateOf
    exact div_mul_cancel₀ spending hbase
  · intro rate₁ rate₂ hle hbase
    unfold levyRevenueOf
    exact mul_le_mul_of_nonneg_right hle hbase
  · intro base₁ base₂ hle hrate
    unfold levyRevenueOf
    exact mul_le_mul_of_nonneg_left hle hrate

#print axioms EndogenousFiscalAndLevySystem.levy_revenue_threshold

/-- **Budget balance identity.** The balance is net revenue less
transfers, infrastructure and upkeep; balanced, surplus and deficit
are exactly the three comparisons of net revenue with spending. -/
theorem budget_balance_identity (c : FiscalSystem) :
    (budgetBalance c = netRevenue c - c.transfers -
      c.infrastructureSpending - c.publicUpkeep) ∧
    (budgetBalance c = 0 ↔ netRevenue c = totalSpending c) ∧
    (0 < budgetBalance c ↔ totalSpending c < netRevenue c) ∧
    (budgetBalance c < 0 ↔ netRevenue c < totalSpending c) ∧
    (totalSpending c = c.transfers + c.infrastructureSpending +
      c.publicUpkeep) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · unfold budgetBalance budgetBalanceOf totalSpending spendingOf
    ring
  · unfold budgetBalance budgetBalanceOf
    constructor <;> intro h <;> linarith
  · unfold budgetBalance budgetBalanceOf
    constructor <;> intro h <;> linarith
  · unfold budgetBalance budgetBalanceOf
    constructor <;> intro h <;> linarith

#print axioms EndogenousFiscalAndLevySystem.budget_balance_identity

/-- **Endogenous rate adjustment.** Raising the rate by a deficit over
the base raises gross revenue by exactly that deficit at a positive
base, so the adjusted rate exactly funds spending; the adjustment is
zero exactly when gross revenue already equals spending. -/
theorem endogenous_rate_adjustment (c : FiscalSystem) :
    (∀ deficit : ℝ, c.taxBase ≠ 0 →
      levyRevenueOf (c.levyRate + deficit / c.taxBase) c.taxBase =
        levyRevenue c + deficit) ∧
    (c.taxBase ≠ 0 →
      levyRevenueOf
          (c.levyRate +
            (totalSpending c - levyRevenue c) / c.taxBase) c.taxBase =
        totalSpending c) ∧
    (∀ surplus : ℝ, c.taxBase ≠ 0 →
      levyRevenueOf (c.levyRate - surplus / c.taxBase) c.taxBase =
        levyRevenue c - surplus) ∧
    (c.taxBase ≠ 0 →
      ((totalSpending c - levyRevenue c) / c.taxBase = 0 ↔
        levyRevenue c = totalSpending c)) := by
  have hadjust : ∀ amount : ℝ, c.taxBase ≠ 0 →
      levyRevenueOf (c.levyRate + amount / c.taxBase) c.taxBase =
        levyRevenue c + amount := by
    intro amount hbase
    unfold levyRevenue levyRevenueOf
    rw [add_mul, div_mul_cancel₀ amount hbase]
  refine ⟨hadjust, ?_, ?_, ?_⟩
  · intro hbase
    rw [hadjust (totalSpending c - levyRevenue c) hbase]
    ring
  · intro surplus hbase
    have h := hadjust (-surplus) hbase
    have heq : c.levyRate - surplus / c.taxBase =
        c.levyRate + (-surplus) / c.taxBase := by ring
    rw [heq, h]
    ring
  · intro hbase
    constructor
    · intro h
      have hnum : totalSpending c - levyRevenue c = 0 := by
        rcases div_eq_zero_iff.1 h with hnum | hzero
        · exact hnum
        · exact absurd hzero hbase
      linarith
    · intro h
      rw [h]
      simp

#print axioms EndogenousFiscalAndLevySystem.endogenous_rate_adjustment

/-- **Reserve dynamics.** The next reserve is non-negative exactly when
the deficit is within the reserve; the target is reached exactly when
the balance covers the target gap; two balances add exactly; a shock
within reserve plus balance is absorbed. -/
theorem reserve_dynamics (c : FiscalSystem) :
    (0 ≤ reserveNext c ↔ -budgetBalance c ≤ c.reserveStock) ∧
    (c.reserveTarget ≤ reserveNext c ↔
      c.reserveTarget - c.reserveStock ≤ budgetBalance c) ∧
    (∀ balance₂ : ℝ,
      c.reserveStock + budgetBalance c + balance₂ =
        reserveNext c + balance₂) ∧
    (c.shockSize ≤ c.reserveStock + budgetBalance c →
      0 ≤ reserveNext c - c.shockSize) ∧
    (c.minimumReserve ≤ reserveNext c ↔
      c.minimumReserve - c.reserveStock ≤ budgetBalance c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold reserveNext
    constructor <;> intro h <;> linarith
  · unfold reserveNext
    constructor <;> intro h <;> linarith
  · intro balance₂
    unfold reserveNext
    ring
  · intro hshock
    unfold reserveNext
    linarith
  · unfold reserveNext
    constructor <;> intro h <;> linarith

#print axioms EndogenousFiscalAndLevySystem.reserve_dynamics

/-- **Progressive levy incidence.** Income at or below the exemption
pays nothing; income above it pays the rate times the excess; levy due
is monotone in income at a non-negative rate; above the exemption the
post-levy gap scales by one minus the rate. -/
theorem progressive_levy_incidence (c : FiscalSystem) :
    (∀ income : ℝ, income ≤ c.exemption →
      levyDueOf c.levyRate c.exemption income = 0) ∧
    (∀ income : ℝ, c.exemption ≤ income →
      levyDueOf c.levyRate c.exemption income =
        c.levyRate * (income - c.exemption)) ∧
    (∀ income₁ : ℝ, ∀ income₂ : ℝ, income₁ ≤ income₂ →
      0 ≤ c.levyRate →
      levyDueOf c.levyRate c.exemption income₁ ≤
        levyDueOf c.levyRate c.exemption income₂) ∧
    (c.exemption ≤ c.income1 → c.exemption ≤ c.income2 →
      postLevyOf c.levyRate c.exemption c.income1 -
          postLevyOf c.levyRate c.exemption c.income2 =
        (1 - c.levyRate) * (c.income1 - c.income2)) ∧
    (∀ income : ℝ, income ≤ c.exemption →
      postLevyOf c.levyRate c.exemption income = income) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro income hbelow
    unfold levyDueOf
    rw [max_eq_right (by linarith : income - c.exemption ≤ 0)]
    ring
  · intro income habove
    unfold levyDueOf
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ income - c.exemption)]
  · intro income₁ income₂ hle hrate
    unfold levyDueOf
    exact mul_le_mul_of_nonneg_left
      (max_le_max (by linarith) le_rfl) hrate
  · intro habove1 habove2
    unfold postLevyOf levyDueOf
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ c.income1 - c.exemption),
      max_eq_left (by linarith : (0 : ℝ) ≤ c.income2 - c.exemption)]
    ring
  · intro income hbelow
    unfold postLevyOf levyDueOf
    rw [max_eq_right (by linarith : income - c.exemption ≤ 0)]
    ring

#print axioms EndogenousFiscalAndLevySystem.progressive_levy_incidence

/-- **Transfers and redistribution.** Net positions sum to transfers
received less levy due; receiving more than levy due is net recipient,
less is net contributor; transfers within net revenue leave exactly
the remainder for infrastructure and upkeep. -/
theorem transfers_and_redistribution (c : FiscalSystem) :
    (∀ transfer₁ : ℝ, ∀ transfer₂ : ℝ,
      (transfer₁ - levyDueOf c.levyRate c.exemption c.income1) +
          (transfer₂ - levyDueOf c.levyRate c.exemption c.income2) =
        (transfer₁ + transfer₂) -
          (levyDueOf c.levyRate c.exemption c.income1 +
            levyDueOf c.levyRate c.exemption c.income2)) ∧
    (∀ transfer : ℝ, ∀ income : ℝ,
      levyDueOf c.levyRate c.exemption income < transfer →
      0 < transfer - levyDueOf c.levyRate c.exemption income) ∧
    (∀ transfer : ℝ, ∀ income : ℝ,
      transfer < levyDueOf c.levyRate c.exemption income →
      transfer - levyDueOf c.levyRate c.exemption income < 0) ∧
    (c.transfers ≤ netRevenue c →
      (c.infrastructureSpending + c.publicUpkeep ≤
          netRevenue c - c.transfers ↔
        0 ≤ budgetBalance c)) ∧
    (c.transferCommitment ≤ c.transfers →
      c.transfers ≤ netRevenue c →
      c.transferCommitment ≤ netRevenue c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro transfer₁ transfer₂
    ring
  · intro transfer income hnet
    linarith
  · intro transfer income hnet
    linarith
  · intro htransfers
    unfold budgetBalance budgetBalanceOf totalSpending spendingOf
    constructor <;> intro h <;> linarith
  · intro hcommit hfunded
    exact le_trans hcommit hfunded

#print axioms EndogenousFiscalAndLevySystem.transfers_and_redistribution

/-- **Compliance and collection.** Net revenue is one minus the
collection-cost rate, times compliance, times rate, times base; it is
positive when all factors are positive in the stated sense; higher
compliance raises it and higher collection cost lowers it at
non-negative values. -/
theorem compliance_and_collection (c : FiscalSystem) :
    (netRevenue c = (1 - c.collectionCostRate) *
      (c.complianceRate * (c.levyRate * c.taxBase))) ∧
    (c.collectionCostRate < 1 → 0 < c.complianceRate →
      0 < c.levyRate → 0 < c.taxBase → 0 < netRevenue c) ∧
    (∀ compliance₁ : ℝ, ∀ compliance₂ : ℝ,
      compliance₁ ≤ compliance₂ → c.collectionCostRate ≤ 1 →
      0 ≤ c.levyRate * c.taxBase →
      netRevenueOf compliance₁ c.collectionCostRate c.levyRate c.taxBase ≤
        netRevenueOf compliance₂ c.collectionCostRate c.levyRate
          c.taxBase) ∧
    (∀ cost₁ : ℝ, ∀ cost₂ : ℝ, cost₁ ≤ cost₂ →
      0 ≤ c.complianceRate * (c.levyRate * c.taxBase) →
      netRevenueOf c.complianceRate cost₂ c.levyRate c.taxBase ≤
        netRevenueOf c.complianceRate cost₁ c.levyRate c.taxBase) ∧
    (netRevenueOf 1 0 c.levyRate c.taxBase = levyRevenue c) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hcost hcompliance hrate hbase
    unfold netRevenue netRevenueOf
    exact mul_pos (by linarith)
      (mul_pos hcompliance (mul_pos hrate hbase))
  · intro compliance₁ compliance₂ hle hcost hbase
    unfold netRevenueOf
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle hbase) (by linarith)
  · intro cost₁ cost₂ hle hcollected
    unfold netRevenueOf
    exact mul_le_mul_of_nonneg_right (by linarith) hcollected
  · unfold netRevenueOf levyRevenue levyRevenueOf
    ring

#print axioms EndogenousFiscalAndLevySystem.compliance_and_collection

/-- **Fiscal stabilisation.** A spending increase lowers the balance by
exactly that increase; at full compliance and zero collection cost a
rate increase raises net revenue by exactly the increase times the
base; a shock within reserve plus balance is absorbed. -/
theorem fiscal_stabilisation (c : FiscalSystem) :
    (∀ extra : ℝ,
      budgetBalanceOf (netRevenue c) (totalSpending c + extra) =
        budgetBalance c - extra) ∧
    (∀ extra : ℝ,
      netRevenueOf 1 0 (c.levyRate + extra) c.taxBase =
        levyRevenue c + extra * c.taxBase) ∧
    (c.shockSize ≤ c.reserveStock + budgetBalance c →
      0 ≤ reserveNext c - c.shockSize) ∧
    (∀ extra : ℝ, extra ≤ budgetBalance c →
      0 ≤ budgetBalanceOf (netRevenue c) (totalSpending c + extra)) ∧
    (totalGrossRevenue c = levyRevenue c + surchargeRevenue c) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro extra
    unfold budgetBalance budgetBalanceOf
    ring
  · intro extra
    unfold netRevenueOf levyRevenue levyRevenueOf
    ring
  · intro hshock
    unfold reserveNext
    linarith
  · intro extra hextra
    unfold budgetBalance budgetBalanceOf at hextra
    unfold budgetBalanceOf
    linarith

#print axioms EndogenousFiscalAndLevySystem.fiscal_stabilisation

/-- **Levy base erosion.** Revenue from the eroded base falls short of
uneroded revenue by exactly rate times erosion times base; eroded
revenue covers spending exactly at the required rate on the eroded
base; full erosion raises nothing at any rate. -/
theorem levy_base_erosion (c : FiscalSystem) :
    (levyRevenue c -
        levyRevenueOf c.levyRate
          ((1 - c.baseErosionRate) * c.taxBase) =
      c.levyRate * c.baseErosionRate * c.taxBase) ∧
    (∀ spending : ℝ, 0 < (1 - c.baseErosionRate) * c.taxBase →
      (spending ≤ levyRevenueOf c.levyRate
          ((1 - c.baseErosionRate) * c.taxBase) ↔
        requiredRateOf spending
            ((1 - c.baseErosionRate) * c.taxBase) ≤ c.levyRate)) ∧
    (∀ rate : ℝ, levyRevenueOf rate ((1 - 1) * c.taxBase) = 0) ∧
    (0 ≤ c.levyRate → 0 ≤ c.baseErosionRate → 0 ≤ c.taxBase →
      levyRevenueOf c.levyRate
          ((1 - c.baseErosionRate) * c.taxBase) ≤ levyRevenue c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold levyRevenue levyRevenueOf
    ring
  · intro spending heroded
    unfold levyRevenueOf requiredRateOf
    rw [div_le_iff₀ heroded]
  · intro rate
    unfold levyRevenueOf
    ring
  · intro hrate herosion hbase
    unfold levyRevenue levyRevenueOf
    nlinarith [mul_nonneg (mul_nonneg hrate herosion) hbase]

#print axioms EndogenousFiscalAndLevySystem.levy_base_erosion

/-- **Intertemporal budget.** Reserve after two periods is the reserve
plus both balances with no interest term; two-period solvency is
exactly cumulative balance at least minus the reserve; equal balances
accumulate to twice the balance. -/
theorem intertemporal_budget (c : FiscalSystem) :
    (∀ balance₂ : ℝ,
      reserveNext c + balance₂ =
        c.reserveStock + (budgetBalance c + balance₂)) ∧
    (∀ balance₂ : ℝ,
      0 ≤ reserveNext c + balance₂ ↔
        -(c.reserveStock) ≤ budgetBalance c + balance₂) ∧
    (reserveNext c + budgetBalance c =
      c.reserveStock + 2 * budgetBalance c) ∧
    (∀ balance₂ : ℝ, ∀ balance₃ : ℝ,
      reserveNext c + balance₂ + balance₃ =
        c.reserveStock + budgetBalance c + balance₂ + balance₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro balance₂
    unfold reserveNext
    ring
  · intro balance₂
    unfold reserveNext
    constructor <;> intro h <;> linarith
  · unfold reserveNext
    ring
  · intro balance₂ balance₃
    unfold reserveNext
    ring

#print axioms EndogenousFiscalAndLevySystem.intertemporal_budget

/-- **Fiscal governance cap.** Spending within the cap share of output
is exactly the stated bound; a rate within a maximum raises at most
the maximum times the base at a non-negative base; cap spending funded
by cap-rate revenue leaves a non-negative balance exactly when cap
revenue covers cap spending. -/
theorem fiscal_governance_cap (c : FiscalSystem) :
    (totalSpending c ≤ c.spendingCapRate * c.output ↔
      totalSpending c - c.spendingCapRate * c.output ≤ 0) ∧
    (∀ maximum : ℝ, c.levyRate ≤ maximum → 0 ≤ c.taxBase →
      levyRevenue c ≤ levyRevenueOf maximum c.taxBase) ∧
    (0 ≤ budgetBalanceOf
        (levyRevenueOf c.spendingCapRate c.taxBase)
        (c.spendingCapRate * c.output) ↔
      c.spendingCapRate * c.output ≤
        levyRevenueOf c.spendingCapRate c.taxBase) ∧
    (totalSpending c ≤ c.spendingCapRate * c.output →
      c.spendingCapRate * c.output ≤ netRevenue c →
      0 ≤ budgetBalance c) := by
  refine ⟨by constructor <;> intro h <;> linarith, ?_, ?_, ?_⟩
  · intro maximum hmaximum hbase
    unfold levyRevenue levyRevenueOf
    exact mul_le_mul_of_nonneg_right hmaximum hbase
  · unfold budgetBalanceOf
    constructor <;> intro h <;> linarith
  · intro hcap hfunded
    unfold budgetBalance budgetBalanceOf
    linarith

#print axioms EndogenousFiscalAndLevySystem.fiscal_governance_cap

/-- **Headline: endogenous fiscal and levy system.** The required rate
funds the spending need; net revenue covering spending gives a
non-negative balance; the deficit adjustment exactly closes the gap; a
deficit within the reserve keeps the next reserve non-negative; income
below the exemption pays nothing; cap spending funded at the cap bound
leaves a non-negative balance. -/
theorem endogenous_fiscal_and_levy_system (c : FiscalSystem) :
    (c.taxBase ≠ 0 →
      levyRevenueOf (requiredRateOf (totalSpending c) c.taxBase)
          c.taxBase =
        totalSpending c) ∧
    (totalSpending c ≤ netRevenue c → 0 ≤ budgetBalance c) ∧
    (c.taxBase ≠ 0 →
      levyRevenueOf
          (c.levyRate +
            (totalSpending c - levyRevenue c) / c.taxBase) c.taxBase =
        totalSpending c) ∧
    (-budgetBalance c ≤ c.reserveStock → 0 ≤ reserveNext c) ∧
    (∀ income : ℝ, income ≤ c.exemption →
      levyDueOf c.levyRate c.exemption income = 0) ∧
    (totalSpending c ≤ c.spendingCapRate * c.output →
      c.spendingCapRate * c.output ≤ netRevenue c →
      0 ≤ budgetBalance c) ∧
    (c.shockSize ≤ c.reserveStock + budgetBalance c →
      0 ≤ reserveNext c - c.shockSize) ∧
    (budgetBalance c = netRevenue c - totalSpending c) := by
  have hthreshold := levy_revenue_threshold c
  have hbalance := budget_balance_identity c
  have hadjust := endogenous_rate_adjustment c
  have hreserve := reserve_dynamics c
  have hincidence := progressive_levy_incidence c
  have hcap := fiscal_governance_cap c
  refine ⟨fun hbase : c.taxBase ≠ 0 =>
      hthreshold.2.1 (totalSpending c) hbase, ?_,
    fun hbase : c.taxBase ≠ 0 => hadjust.2.1 hbase,
    fun hdeficit : -budgetBalance c ≤ c.reserveStock =>
      hreserve.1.2 hdeficit,
    hincidence.1, hcap.2.2.2,
    fun hshock : c.shockSize ≤ c.reserveStock + budgetBalance c =>
      hreserve.2.2.2.1 hshock, rfl⟩
  intro hcover
  unfold budgetBalance budgetBalanceOf
  linarith

#print axioms EndogenousFiscalAndLevySystem.endogenous_fiscal_and_levy_system

/-- **NEGATIVE: a reserve below the deficit does not stabilise.** Net
revenue `120` against spending `180` is a deficit of `60`; a reserve
of `40` falls to `-20`. -/
theorem deficit_beyond_reserve_NEGATIVE :
    (budgetBalanceOf 120 180 = -60) ∧
    (budgetBalanceOf 120 180 < 0) ∧
    ((40 : ℝ) + budgetBalanceOf 120 180 = -20) ∧
    ((40 : ℝ) + budgetBalanceOf 120 180 < 0) ∧
    ((60 : ℝ) - 40 = 20) ∧
    (∀ reserve : ℝ, ∀ deficit : ℝ, reserve < deficit →
      reserve - deficit < 0) := by
  refine ⟨by norm_num [budgetBalanceOf], by norm_num [budgetBalanceOf],
    by norm_num [budgetBalanceOf], by norm_num [budgetBalanceOf],
    by norm_num, ?_⟩
  intro reserve deficit hbelow
  linarith

#print axioms EndogenousFiscalAndLevySystem.deficit_beyond_reserve_NEGATIVE

/-- **NEGATIVE: a higher rate on an eroded base can raise less.** Rate
`1 / 10` on base `2000` raises `200`; rate `3 / 20` on eroded base
`1000` raises only `150`, although the rate rose. Arithmetic at
supplied numbers, with no behavioural claim. -/
theorem base_erosion_NEGATIVE :
    (levyRevenueOf (1 / 10) 2000 = 200) ∧
    (levyRevenueOf (3 / 20) 1000 = 150) ∧
    ((1 : ℝ) / 10 < 3 / 20) ∧
    (levyRevenueOf (3 / 20) 1000 < levyRevenueOf (1 / 10) 2000) ∧
    (levyRevenueOf (1 / 10) 2000 - levyRevenueOf (3 / 20) 1000 = 50) ∧
    ((1000 : ℝ) = (1 - 1 / 2) * 2000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [levyRevenueOf]

#print axioms EndogenousFiscalAndLevySystem.base_erosion_NEGATIVE

/-- **NEGATIVE: an unfunded transfer commitment.** A commitment of
`260` against net revenue `162` and reserve `90` exceeds both together
by `8`; paying it from revenue and reserve drives the reserve
negative. -/
theorem unfunded_transfer_NEGATIVE :
    ((162 : ℝ) + 90 = 252) ∧
    ((260 : ℝ) - (162 + 90) = 8) ∧
    (162 + 90 < (260 : ℝ)) ∧
    ((90 : ℝ) + (162 - 260) = -8) ∧
    ((90 : ℝ) + (162 - 260) < 0) ∧
    (∀ commitment : ℝ, ∀ revenue : ℝ, ∀ reserve : ℝ,
      revenue + reserve < commitment →
      reserve + (revenue - commitment) < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro commitment revenue reserve hbelow
  linarith

#print axioms EndogenousFiscalAndLevySystem.unfunded_transfer_NEGATIVE

/-- **NEGATIVE: a zero base funds nothing at any rate.** At base `0`
every rate raises exactly zero, so positive spending is unfunded at
every rate and no required rate exists. -/
theorem zero_base_NEGATIVE :
    (∀ rate : ℝ, levyRevenueOf rate 0 = 0) ∧
    (∀ rate : ℝ, ∀ spending : ℝ, 0 < spending →
      levyRevenueOf rate 0 < spending) ∧
    (levyRevenueOf (1 / 10) 0 = 0) ∧
    (levyRevenueOf 1 0 = 0) ∧
    (¬ ∃ rate : ℝ, levyRevenueOf rate 0 = 150) := by
  refine ⟨?_, ?_, by norm_num [levyRevenueOf],
    by norm_num [levyRevenueOf], ?_⟩
  · intro rate
    unfold levyRevenueOf
    ring
  · intro rate spending hspending
    unfold levyRevenueOf
    simp
    exact hspending
  · rintro ⟨rate, hrate⟩
    unfold levyRevenueOf at hrate
    simp at hrate

#print axioms EndogenousFiscalAndLevySystem.zero_base_NEGATIVE

/-- **Cited landed legs.** Stage 1087: levy with equal transfer keeps
total income, shrinks gaps, keeps order below a unit rate, and
transfers plus infrastructure spend exactly the levy. Stage 1086:
estate levy at an exact geometric rate toward the equal share, total
share one, zero levy persists. Stage 1088: mixed payout pays exactly
the total with a floor for every holder. -/
theorem cited_fiscal_legs_beside_headline {ι : Type} [Fintype ι] [Nonempty ι] :
    (∀ τ : ℝ, ∀ y : ι → ℝ,
      ∑ i : ι, TaxRedistribution.post τ y i = ∑ i : ι, y i) ∧
    (∀ τ : ℝ, ∀ y : ι → ℝ, ∀ i : ι, ∀ j : ι,
      TaxRedistribution.post τ y i - TaxRedistribution.post τ y j =
        (1 - τ) * (y i - y j)) ∧
    (∀ τ : ℝ, τ < 1 → ∀ y : ι → ℝ, ∀ i : ι, ∀ j : ι,
      y i ≤ y j →
      TaxRedistribution.post τ y i ≤ TaxRedistribution.post τ y j) ∧
    (∀ σ : ℝ, ∀ τ : ℝ, ∀ Y : ℝ,
      (1 - σ) * τ * Y + σ * τ * Y = τ * Y) ∧
    (∀ τ : ℝ, ∀ N : ℝ, ∀ x : ℝ, ∀ n : ℕ,
      Inheritance.levy τ N x n - 1 / N = (1 - τ) ^ n * (x - 1 / N)) ∧
    (∀ x : ι → ℝ, (∑ i : ι, x i = 1) → ∀ τ : ℝ,
      (Fintype.card ι : ℝ) ≠ 0 →
      ∑ i : ι, ((1 - τ) * x i + τ / Fintype.card ι) = 1) ∧
    (∀ N : ℝ, ∀ x : ℝ, ∀ n : ℕ, Inheritance.levy 0 N x n = x) ∧
    (∀ x : ι → ℝ, (∑ i : ι, x i = 1) → ∀ μ : ℝ, ∀ T : ℝ,
      ∑ i : ι, GovernanceComparison.mix μ T x i = T) ∧
    (∀ μ : ℝ, ∀ T : ℝ, μ ≤ 1 → 0 ≤ T → ∀ x : ι → ℝ,
      (∀ i : ι, 0 ≤ x i) → ∀ i : ι,
      μ * T / Fintype.card ι ≤ GovernanceComparison.mix μ T x i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ y
    exact TaxRedistribution.post_total (ι := ι) τ y
  · intro τ y i j
    exact TaxRedistribution.post_gap (ι := ι) τ y i j
  · intro τ hτ y i j horder
    exact TaxRedistribution.post_rank (ι := ι) (τ := τ) hτ
      (y := y) (i := i) (j := j) horder
  · intro σ τ Y
    exact TaxRedistribution.infrastructure_budget σ τ Y
  · intro τ N x n
    exact Inheritance.levy_closed τ N x n
  · intro x hx τ hN
    exact Inheritance.levy_total (ι := ι) (x := x) hx τ hN
  · intro N x n
    exact Inheritance.no_levy_persists N x n
  · intro x hx μ T
    exact GovernanceComparison.mix_total (ι := ι) (x := x) hx μ T
  · intro μ T hμ hT x hx i
    exact GovernanceComparison.mix_floor (ι := ι) (μ := μ) (T := T)
      hμ hT (x := x) hx i

#print axioms EndogenousFiscalAndLevySystem.cited_fiscal_legs_beside_headline

/-- **Concrete witness.** Base `2000`, rate `1 / 10`, gross `200`,
collected `180`, net `162`; spending `150`, balance `12`; reserve
`100`, next `112`, target gap `60`; levies due `40` and `10`,
post-levy `460` and `190`, gap `270`; surcharge `20`, total gross
`220`; cap `250`; eroded revenue `150`. -/
theorem witness_concrete :
    (levyRevenue witnessSystem = 200) ∧
    (collectedOf witnessSystem.complianceRate witnessSystem.levyRate
      witnessSystem.taxBase = 180) ∧
    (netRevenue witnessSystem = 162) ∧
    (totalSpending witnessSystem = 150) ∧
    (budgetBalance witnessSystem = 12) ∧
    (reserveNext witnessSystem = 112) ∧
    (witnessSystem.reserveTarget - witnessSystem.reserveStock = 60) ∧
    (levyDueOf witnessSystem.levyRate witnessSystem.exemption
      witnessSystem.income1 = 40) ∧
    (levyDueOf witnessSystem.levyRate witnessSystem.exemption
      witnessSystem.income2 = 10) ∧
    (postLevyOf witnessSystem.levyRate witnessSystem.exemption
      witnessSystem.income1 = 460) ∧
    (postLevyOf witnessSystem.levyRate witnessSystem.exemption
      witnessSystem.income2 = 190) ∧
    (postLevyOf witnessSystem.levyRate witnessSystem.exemption
        witnessSystem.income1 -
      postLevyOf witnessSystem.levyRate witnessSystem.exemption
        witnessSystem.income2 = 270) ∧
    (surchargeRevenue witnessSystem = 20) ∧
    (totalGrossRevenue witnessSystem = 220) ∧
    (witnessSystem.spendingCapRate * witnessSystem.output = 250) ∧
    (totalSpending witnessSystem ≤
      witnessSystem.spendingCapRate * witnessSystem.output) ∧
    (levyRevenueOf witnessSystem.levyRate
      ((1 - witnessSystem.baseErosionRate) * witnessSystem.taxBase) =
      150) ∧
    (witnessSystem.minimumReserve ≤ reserveNext witnessSystem) ∧
    (witnessSystem.transferCommitment ≤ witnessSystem.transfers) ∧
    (0 < budgetBalance witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [levyRevenue, levyRevenueOf, collectedOf, netRevenue,
      netRevenueOf, totalSpending, spendingOf, budgetBalance,
      budgetBalanceOf, reserveNext, levyDueOf, postLevyOf,
      surchargeRevenue, totalGrossRevenue, witnessSystem]

#print axioms EndogenousFiscalAndLevySystem.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (witnessSystem.taxBase ≠ 0) ∧
    (levyRevenueOf (requiredRateOf (totalSpending witnessSystem) witnessSystem.taxBase)
          witnessSystem.taxBase =
        totalSpending witnessSystem) := by
  refine ⟨?_, ?_⟩
  · norm_num [witnessSystem]
  · exact (endogenous_fiscal_and_levy_system witnessSystem).1 (by norm_num [witnessSystem])
#print axioms EndogenousFiscalAndLevySystem.headline_witness

end

end EndogenousFiscalAndLevySystem
