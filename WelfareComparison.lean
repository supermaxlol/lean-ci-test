/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InvestmentEquivalence
import CollateralConstraint
import LossIncidenceRegimes
import EquityDebt
import HeteroCRRADebt
import InnesDebt
import MoralHazardLL
import HomotheticFixedClaim

/-!
# Welfare comparison of the regimes (Stage 1299)

Milestone 8 compares one restricted economy with interest-bearing
debt banned (R0, ownership and profit-sharing only) and allowed
(R1). Stage 1294 showed investment coincides when nothing binds;
Stage 1295 showed collateral can shut a zero-land operator out of
R1 while profit-sharing funds the same operator in R0; Stage 1296
showed total loss is identical in both arms and only its
assignment differs. This stage asks whether either regime is
better, and answers that there is no general ranking.

**Criterion, chosen explicitly.** Pareto dominance on the
consumption vector of the two agents in each exhibit (operator
and funder). Log utility is strictly increasing, so consumption
Pareto dominance is utility Pareto dominance for the restricted
economy's households; no cardinal aggregation across agents is
used. Governance payoff channels are not welfare and are not
used. The CRRA and friction results cited at the boundary
(Stages 354, 327, 321) carry their own criteria and are labelled
boundary transports, not legs of the exhibits.

**Results.** `r0_pareto_dominates_exhibit`: at the Stage 1295
witness numbers (land `(0, 2)`, pledgeability `1 / 2`, amount
sought `1 / 2`, gross return `3 / 2`), the zero-land operator
invests `0` in R1 and `1 / 2` in R0; with base consumption `1`
each and profit share `2 / 3` to the funder, consumption is
`(5 / 4, 1)` in R0 against `(1, 1)` in R1 — R0 Pareto-dominates,
the funder exactly compensated, the operator strictly better.
`r1_pareto_dominates_exhibit`: a borrower with land `2` at the
same pledgeability borrows `1 / 2` at gross rate `5 / 4`, face
`5 / 8`, output `3 / 4`; consumption is `(9 / 8, 9 / 8)` in R1
against `(1, 1)` in R0, where no subscription saving is offered
(Stage 1295 `r0_access_not_free`: zero offered saving clears
nothing) — R1 Pareto-dominates. The participation difference is
supplied and stated: the funder in the second exhibit lends but
does not subscribe, the heterogeneous-attitudes configuration of
Stage 354, transported as a boundary leg in
`ranking_needs_criterion`.

**NEGATIVE (headline).** `no_general_ranking`: the conjunction of
the two exhibits. "Interest-free is better" is not a theorem
without conditions, and neither is its converse. Companion
`ranking_needs_criterion`: at common homothetic preferences zero
debt is the unique optimum (Stage 285) and a fixed claim is
strictly costly (Stage 270), while heterogeneous CRRA attitudes
trade the bond (Stage 354), debt is the optimal shape under
MLRP (Stage 327), and debt beats profit-sharing under moral
hazard at equal lender payment (Stage 321). The preference and
friction assumptions are load-bearing; a ranking stated without
them is not a result about either regime.

**Built on.** Stage 1294 `InvestmentEquivalence`
(`investment_equivalence_witness`: the arms coincide when
nothing binds, so the exhibits must and do turn on what binds),
Stage 1295 `CollateralConstraint` (`collateral_witness`,
`r0_access_not_free`), Stage 1296 `LossIncidenceRegimes`
(`loss_incidence_witness`: equal total loss, different
assignment), Stage 1291 payoff shape via Stage 1296's imports
(`debtPayoff`, `residual`), Stages 285, 270, 354, 327, 321 at
the boundary.

**Status: PARTIAL, headline NEGATIVE.** Exhibits, not a
characterisation. Sufficient conditions for R0 dominance are
Stage 1300; necessity is OPEN. Each exhibit is one date, two
agents, deterministic output; consumption accounting is stated
in the definitions and every number is computed.

**Not claimed.** Any ranking at other parameters, any cardinal
welfare comparison, that the funder's participation difference
in the second exhibit is derived rather than supplied, or any
number about a real economy.
-/

namespace WelfareComparison

/-- Pareto dominance on consumption vectors: every agent weakly
better, some agent strictly better. The criterion of this stage,
stated once and used in both exhibits. -/
def ParetoDominates {ι : Type*} (c d : ι → ℝ) : Prop :=
  (∀ i, d i ≤ c i) ∧ ∃ i, d i < c i

/-- Operator consumption under profit-sharing: base consumption
plus the operator's retained share `1 - share` of gross output
`gross * inv`. The operator funds nothing. -/
def operatorConsumption (base gross inv share : ℝ) : ℝ :=
  base + (1 - share) * (gross * inv)

/-- Funder consumption under profit-sharing: base consumption,
less the amount funded, plus the funder's share of gross
output. -/
def funderConsumption (base funded gross inv share : ℝ) : ℝ :=
  base - funded + share * (gross * inv)

/-- Borrower consumption under debt: base consumption plus the
Stage 1291 residual of output over face. -/
def borrowerConsumption (base face gross inv : ℝ) : ℝ :=
  base + DebtContractPrimitive.residual face (gross * inv)

/-- Lender consumption under debt: base consumption, less
principal, plus the Stage 1291 debt payoff. -/
def lenderConsumption (base principal face gross inv : ℝ) : ℝ :=
  base - principal
    + DebtContractPrimitive.debtPayoff face (gross * inv)

/-- Exhibit one, R0 consumption: base `1` each, gross return
`3 / 2`, investment `1 / 2` (Stage 1295 witness), funder share
`2 / 3`, amount funded `1 / 2`. Operator first, funder second. -/
noncomputable def exhibitR0Consumption : Fin 2 → ℝ :=
  ![operatorConsumption 1 (3 / 2) (1 / 2) (2 / 3),
    funderConsumption 1 (1 / 2) (3 / 2) (1 / 2) (2 / 3)]

/-- Exhibit one, R1 consumption: the zero-land operator invests
`0` (Stage 1295 witness), so both agents consume base `1`. -/
noncomputable def exhibitR1Consumption : Fin 2 → ℝ :=
  ![operatorConsumption 1 (3 / 2) 0 (2 / 3),
    funderConsumption 1 0 (3 / 2) 0 (2 / 3)]

/-- Exhibit two, R1 consumption: base `1` each, principal
`1 / 2`, gross rate `5 / 4` so face `5 / 8`, gross return
`3 / 2`, investment `1 / 2`. Borrower first, lender second. -/
noncomputable def exhibitDebtConsumption : Fin 2 → ℝ :=
  ![borrowerConsumption 1 (5 / 8) (3 / 2) (1 / 2),
    lenderConsumption 1 (1 / 2) (5 / 8) (3 / 2) (1 / 2)]

/-- Exhibit two, R0 consumption: no subscription saving is
offered, investment is `0`, both agents consume base `1`. -/
noncomputable def exhibitNoSubscriptionConsumption : Fin 2 → ℝ :=
  ![operatorConsumption 1 (3 / 2) 0 (2 / 3),
    funderConsumption 1 0 (3 / 2) 0 (2 / 3)]

/-- **R0 Pareto-dominates in exhibit one.** At the Stage 1295
witness numbers the zero-land operator's R1 investment is `0`
and R0 investment is `1 / 2` (cited, not recomputed); consumption
is `(5 / 4, 1)` in R0 against `(1, 1)` in R1. Collateral binds
in R1, profit-sharing does not need it in R0, and the funder is
exactly compensated at share `2 / 3`. -/
theorem r0_pareto_dominates_exhibit :
    CollateralConstraint.investmentR1
        CollateralConstraint.witnessTerms
        CollateralConstraint.witnessOp 0 = 0 ∧
    CollateralConstraint.investmentR0
        (EndogenousComputeSubscriptions.subscribed
          CollateralConstraint.witnessMarket)
        CollateralConstraint.witnessOp 0 = 1 / 2 ∧
    exhibitR0Consumption = ![5 / 4, 1] ∧
    exhibitR1Consumption = ![1, 1] ∧
    ParetoDominates exhibitR0Consumption
      exhibitR1Consumption := by
  obtain ⟨-, -, -, hR1, -, -, -, -, hR0, -⟩ :=
    CollateralConstraint.collateral_witness
  refine ⟨hR1, hR0, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      norm_num [exhibitR0Consumption, operatorConsumption,
        funderConsumption]
  · funext i
    fin_cases i <;>
      norm_num [exhibitR1Consumption, operatorConsumption,
        funderConsumption]
  · intro i
    fin_cases i <;>
      norm_num [exhibitR0Consumption, exhibitR1Consumption,
        operatorConsumption, funderConsumption]
  · refine ⟨0, ?_⟩
    norm_num [exhibitR0Consumption, exhibitR1Consumption,
      operatorConsumption, funderConsumption]

/-- **R1 Pareto-dominates in exhibit two.** The borrower has
land, so the collateral bound `1 / 2 * 2 = 1` covers the amount
sought and R1 investment is `1 / 2` (Stage 1295 witness, second
operator). In R0 no subscription saving is offered: by Stage
1295 `r0_access_not_free` nothing clears and R0 investment at
zero subscribed funds is `0`. Consumption is `(9 / 8, 9 / 8)`
in R1 against `(1, 1)` in R0. The funder's participation
difference — lends, does not subscribe — is supplied; Stage
354 is the boundary result behind it. -/
theorem r1_pareto_dominates_exhibit :
    CollateralConstraint.investmentR1
        CollateralConstraint.witnessTerms
        CollateralConstraint.witnessOp 1 = 1 / 2 ∧
    CollateralConstraint.investmentR0 0
        CollateralConstraint.witnessOp 1 = 0 ∧
    exhibitDebtConsumption = ![9 / 8, 9 / 8] ∧
    exhibitNoSubscriptionConsumption = ![1, 1] ∧
    ParetoDominates exhibitDebtConsumption
      exhibitNoSubscriptionConsumption := by
  obtain ⟨-, -, -, -, hR1, -, -, -, -, -⟩ :=
    CollateralConstraint.collateral_witness
  have hzero : CollateralConstraint.investmentR0 0
      CollateralConstraint.witnessOp 1 = 0 := by
    norm_num [CollateralConstraint.investmentR0,
      CollateralConstraint.investmentR0At,
      CollateralConstraint.witnessOp]
  refine ⟨hR1, hzero, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      norm_num [exhibitDebtConsumption, borrowerConsumption,
        lenderConsumption, DebtContractPrimitive.residual,
        DebtContractPrimitive.debtPayoff]
  · funext i
    fin_cases i <;>
      norm_num [exhibitNoSubscriptionConsumption,
        operatorConsumption, funderConsumption]
  · intro i
    fin_cases i <;>
      norm_num [exhibitDebtConsumption,
        exhibitNoSubscriptionConsumption, borrowerConsumption,
        lenderConsumption, operatorConsumption, funderConsumption,
        DebtContractPrimitive.residual,
        DebtContractPrimitive.debtPayoff]
  · refine ⟨0, ?_⟩
    norm_num [exhibitDebtConsumption,
      exhibitNoSubscriptionConsumption, borrowerConsumption,
      operatorConsumption, DebtContractPrimitive.residual]

/-- **NEGATIVE (headline): no general ranking.** One economy
where R0 Pareto-dominates R1 and one where R1 Pareto-dominates
R0, at the same gross return and amount sought. "Interest-free
is better" is not a theorem without conditions; neither is its
converse. The Stage 1294 equivalence witness and Stage 1296
loss-incidence witness are cited as legs: when nothing binds
the arms coincide, and total loss is the same in both arms, so
the ranking turns entirely on what binds — collateral,
participation, assignment. -/
theorem no_general_ranking :
    ParetoDominates exhibitR0Consumption
      exhibitR1Consumption ∧
    ParetoDominates exhibitDebtConsumption
      exhibitNoSubscriptionConsumption ∧
    FundingPortfolioAndGoodsClosure.invCOf 1
        (InvestmentEquivalence.armFunds ⟨0, 3 / 4, 1 / 4, 0, 0⟩)
        (1 / 2) = 1 / 2 ∧
    LossIncidenceRegimes.lossOf (3 / 2) (1 / 2) ![1 / 2, 2] 0
      = 3 / 2 := by
  obtain ⟨-, -, -, -, hR0⟩ := r0_pareto_dominates_exhibit
  obtain ⟨-, -, -, -, hR1⟩ := r1_pareto_dominates_exhibit
  obtain ⟨-, -, -, hEq, -, -, -, -, -⟩ :=
    InvestmentEquivalence.investment_equivalence_witness
  obtain ⟨hLoss, -⟩ :=
    LossIncidenceRegimes.loss_incidence_witness
  exact ⟨hR0, hR1, hEq, hLoss⟩

/-- **NEGATIVE companion: ranking needs its criterion and its
assumptions.** Boundary transports, each in its own economy and
criterion, labelled as such. Common homothetic preferences:
zero debt is the unique optimum (Stage 285
`debt_zero_unique`) and a fixed claim on top of ownership is
strictly costly (Stage 270 `fixed_claim_strictly_worse`).
Heterogeneous CRRA attitudes: the bond is traded (Stage 354
`hetero_crra_debt_traded`). MLRP friction: debt is the optimal
contract shape (Stage 327 `debt_optimal`). Moral hazard: debt
beats profit-sharing at equal lender payment (Stage 321
`debt_beats_share`). Same aggregates, opposite conclusions —
the preference and friction assumptions are load-bearing. -/
theorem ranking_needs_criterion :
    (∀ (π Y : Fin 2 → ℝ) (u m h : ℝ → ℝ) (e θ b : ℝ),
      (∀ s, 0 < π s) → (∀ s, 0 < Y s) → 0 < e →
      (∀ c d : ℝ, 0 < c → 0 < d → c ≠ d →
        u c < u d + m d * (c - d)) →
      (∀ y : ℝ, 0 < y → m (e * y) = h e * m y) → 0 ≤ h e →
      (∀ s, 0 < θ * Y s + b) →
      θ * (∑ s, π s * m (Y s) * Y s)
          + b * (∑ s, π s * m (Y s))
        ≤ e * (∑ s, π s * m (Y s) * Y s) →
      ∑ s, π s * u (e * Y s)
        ≤ ∑ s, π s * u (θ * Y s + b) →
      ∀ s₁ s₂ : Fin 2, Y s₁ ≠ Y s₂ → θ = e ∧ b = 0) ∧
    (∀ (π Y : Fin 2 → ℝ) (u m h : ℝ → ℝ) (w : ℝ),
      (∀ s, 0 < π s) → (∀ s, 0 < Y s) → 0 < w →
      (∀ a b : ℝ, 0 < a → 0 < b → a ≠ b →
        u a < u b + m b * (a - b)) →
      (∀ y : ℝ, 0 < y → m (w * y) = h w * m y) → 0 ≤ h w →
      ∀ (a b : ℝ), b ≠ 0 → ∀ s₁ s₂ : Fin 2, Y s₁ ≠ Y s₂ →
      (∀ s, 0 < a * Y s - b) →
      ∑ s, π s * m (Y s) * (a * Y s - b)
        ≤ w * ∑ s, π s * m (Y s) * Y s →
      ∑ s, π s * u (a * Y s - b)
        < ∑ s, π s * u (w * Y s)) ∧
    (∀ (π Y : Fin 2 → ℝ), (∀ s, 0 ≤ π s) →
      (∀ s, 0 < Y s) →
      (∃ s t, 0 < π s ∧ 0 < π t ∧ Y s < Y t) →
      ∀ (qE qB : ℝ), 0 < qB → ∀ (γ : Fin 2 → ℝ)
      (u : Fin 2 → ℝ → ℝ),
      (∀ i, ∀ c > 0, HasDerivAt (u i) (c ^ (-γ i)) c) →
      ∀ (θ b : Fin 2 → ℝ),
      (∀ i s, 0 < θ i * Y s + b i) →
      (∀ i θ' b', qE * θ' + qB * b' = qE * θ i + qB * b i →
        (∀ s, 0 < θ' * Y s + b') →
        ∑ s, π s * u i (θ' * Y s + b')
          ≤ ∑ s, π s * u i (θ i * Y s + b i)) →
      (∃ i j, γ i < γ j) → ∃ i, b i ≠ 0) ∧
    (∀ (πL l y R : Fin 2 → ℝ),
      (∀ ω, 0 ≤ πL ω) → (∀ ω, 0 < l ω) →
      (∀ ω, 0 ≤ y ω) →
      (∀ ω ω', y ω ≤ y ω' → l ω ≤ l ω') →
      (∀ ω, 0 ≤ R ω) → (∀ ω, R ω ≤ y ω) →
      (∀ ω ω', y ω ≤ y ω' → R ω ≤ R ω') →
      ∃ D', 0 ≤ D' ∧
        ∑ ω, l ω * πL ω * min (y ω) D'
          = ∑ ω, l ω * πL ω * R ω ∧
        ∑ ω, πL ω * R ω
          ≤ ∑ ω, πL ω * min (y ω) D') ∧
    ((∀ s, MoralHazardLL.exD s = min (MoralHazardLL.exY s) 1) ∧
      MoralHazardLL.IC MoralHazardLL.exH MoralHazardLL.exL
        MoralHazardLL.exY MoralHazardLL.exD (1 / 2) ∧
      MoralHazardLL.Ex MoralHazardLL.exH MoralHazardLL.exD
        = 9 / 10 ∧
      MoralHazardLL.Ex MoralHazardLL.exH
          (fun s => 3 / 7 * MoralHazardLL.exY s) = 9 / 10 ∧
      ¬ MoralHazardLL.IC MoralHazardLL.exH MoralHazardLL.exL
          MoralHazardLL.exY
          (fun s => 3 / 7 * MoralHazardLL.exY s) (1 / 2)) := by
  refine ⟨fun π Y u m h e θ b hπ hY he hsg hhom hh hc hbud
      hopt s₁ s₂ hne =>
    EquityDebt.debt_zero_unique π Y u m h e θ b hπ hY he hsg
      hhom hh hc hbud hopt s₁ s₂ hne, ?_, ?_, ?_,
    MoralHazardLL.debt_beats_share⟩
  · intro π Y u m h w hπ hY hw hsg hhom hh a b hb s₁ s₂ hvar
      hpos hbud
    exact HomotheticFixedClaim.fixed_claim_strictly_worse π Y
      u m h w hπ hY hw hsg hhom hh a b hb s₁ s₂ hvar hpos hbud
  · intro π Y hπ hY hvar qE qB hqB γ u hu θ b hpos hopt hγ
    exact HeteroCRRADebt.hetero_crra_debt_traded π Y hπ hY
      hvar qE qB hqB γ u hu θ b hpos hopt hγ
  · intro πL l y R hL hl hy hmlrp hR0 hR hmono
    exact InnesDebt.debt_optimal πL l y R hL hl hy hmlrp hR0
      hR hmono

/-- **Non-vacuity witness, both directions computed.** Exhibit
one consumption `(5 / 4, 1)` against `(1, 1)`; exhibit two
consumption `(9 / 8, 9 / 8)` against `(1, 1)`; both Pareto
comparisons strict for the operator/borrower and weak for the
funder/lender; gross return `3 / 2` and amount sought `1 / 2`
in both exhibits, so the ranking flip is not a return or scale
difference. -/
theorem welfare_comparison_witness :
    exhibitR0Consumption 0 = 5 / 4 ∧
    exhibitR0Consumption 1 = 1 ∧
    exhibitR1Consumption = ![1, 1] ∧
    exhibitDebtConsumption 0 = 9 / 8 ∧
    exhibitDebtConsumption 1 = 9 / 8 ∧
    exhibitNoSubscriptionConsumption = ![1, 1] ∧
    ParetoDominates exhibitR0Consumption
      exhibitR1Consumption ∧
    ParetoDominates exhibitDebtConsumption
      exhibitNoSubscriptionConsumption := by
  obtain ⟨-, -, -, -, hR0⟩ := r0_pareto_dominates_exhibit
  obtain ⟨-, -, -, -, hR1⟩ := r1_pareto_dominates_exhibit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hR0, hR1⟩ <;>
    norm_num [exhibitR0Consumption, exhibitR1Consumption,
      exhibitDebtConsumption, exhibitNoSubscriptionConsumption,
      operatorConsumption, funderConsumption,
      borrowerConsumption, lenderConsumption,
      DebtContractPrimitive.residual,
      DebtContractPrimitive.debtPayoff]

end WelfareComparison

#print axioms WelfareComparison.ParetoDominates
#print axioms WelfareComparison.operatorConsumption
#print axioms WelfareComparison.funderConsumption
#print axioms WelfareComparison.borrowerConsumption
#print axioms WelfareComparison.lenderConsumption
#print axioms WelfareComparison.exhibitR0Consumption
#print axioms WelfareComparison.exhibitR1Consumption
#print axioms WelfareComparison.exhibitDebtConsumption
#print axioms WelfareComparison.exhibitNoSubscriptionConsumption
#print axioms WelfareComparison.r0_pareto_dominates_exhibit
#print axioms WelfareComparison.r1_pareto_dominates_exhibit
#print axioms WelfareComparison.no_general_ranking
#print axioms WelfareComparison.ranking_needs_criterion
#print axioms WelfareComparison.welfare_comparison_witness
