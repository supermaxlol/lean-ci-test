/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityBinding
import DeterministicEndogenousEquilibrium

/-!
# Household closure fixed point (Stage 1636, Gate B capstone)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1636:
`HouseholdClosureFixedPoint`. Separate draft; not integrated into the
formal library and not published. Classified COMPOSE by the overlap
audit, and the first stopping point: new only if dividends, wages,
returns and ownership are consistent at one tuple with `s`, `κ_i`,
`m_i` derived there, differentiated from the compute-regime household
leg of Stage 1321. This file composes at one date `t` of one Stage
1321 deterministic equilibrium tuple: Stage 1318
`equilibrium_household_binding` and `kappa_pinned`, Stage 1321
`same_tuple_legs`, the Stage 1248 dividend aggregate, and Stage 1318
`kappa_not_identified_on_path` carried inside the headline. No state,
selection, saving concept or successor map is redefined.

**What is derived at the tuple, and what is not.** Non-labour income
is derived: `m_i` is `dividendIncome` at the tuple's own shares, rent,
capital, labour and compute quantity, it enters the labour optimality
condition and type income, and its mass-weighted aggregate is exactly
the rent bill. Aggregate saving is derived as a level: `savingsAt` at
the tuple equals the mass-weighted sum of type saving, each type
saving the Stage 1249 marginal rate at its own patience `βi i` and the
tuple's goods return times its derived income, alongside the spending
identity `θ * expenditureAt = γ * outputAt`. Ownership weights are
derived only conditionally: `par.κ = par.βi`, the saving best response
is the patience singleton, and the successor shares are the Stage 1257
patience-weighted `shareSuccessor`, but only under the named
identification hypotheses `par.σ = 1`, `par.κ = weightsOf par` and the
used-rule agreement `hlam`. The headline therefore also carries the
scale NEGATIVE: the successor shares alone do not identify `κ`, since
rescaled patience weights give the same saving step. Gate B is met
only in this conditional form.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (including fields `par.s`, `par.κ`, `par.m`, `par.βi`, `par.μ`), validity `V`, menu, domain bounds `b`, horizon `T`, date `t < T` | Supplied |
| Equilibrium tuple `eq` itself | Supplied hypothesis; existence under a closed good set is Stage 1321 `deterministic_exists`, not reproved here |
| Strictly positive masses `hμ` (Stage 1024 validity gives only `0 ≤ par.μ i`) | Supplied hypothesis, needed for the rent-bill aggregate |
| Identification `hσ : par.σ = 1`, `hκ : par.κ = weightsOf par`, used-rule agreement `hlam` | Supplied hypotheses; the `κ` conclusion is conditional on them |
| Distribution `sel.D` inside type income, retained earnings `sel.retained` in funding | Supplied selection coordinates; transfers beyond dividends are not derived here |
| `m_i = dividendIncome … i` at the tuple, in labour optimality and income; aggregate `∑ i, par.μ i * m_i = rent bill` | Derived (Stages 1318, 1248) |
| Wage at the tuple inside labour optimality; aggregate labour `sel.L` as stored hours and as the labour-map fixed point | Derived (Stages 1318, 1321) |
| Type saving `= marginalSavingRate (par.βi i) (goodsReturn …) * incomeOf … i`, income non-negative | Derived (Stage 1318 `Binding.income_saving`) |
| Aggregate saving level `savingsAt` as the mass-weighted sum of derived type saving, non-negative; `θ * expenditureAt = γ * outputAt`, both positive | Derived (Stages 1318, 1321) |
| Saving share of output equal to the supplied field `par.s` or to the Stage 1106 stationary pin `s*` | Not claimed; no such identification is proved at this transition tuple |
| `par.κ = par.βi`, saving best response `= {par.βi i}`, successor `= shareSuccessor …`, successor also in `stepK … par.κ` form | Derived conditionally on `hσ`, `hκ`, `hlam` (Stage 1318 `kappa_pinned`) |
| Identification of `κ` from successor shares alone | NEGATIVE, inside the headline: a distinct positive weight profile and every nonzero rescaling of `par.βi` give the same saving step (Stage 1318) |
| Price `= unitCost par.q par.a`, settlement cash `= investmentCash`, funding of the allocation from derived saving plus retained earnings, capital successor, simplex shares | Derived (Stage 1321 `same_tuple_legs`) |
| Price formation beyond the unit-cost pin, issuance from derived saving, firm/ownership block closure | Not claimed; Stages 1638--1646 |

**NEGATIVE.** `kappa_doubling_not_identified_NEGATIVE`: doubling every
patience weight changes the weight profile but not the saving step at
the tuple's shares, so successor ownership cannot by itself pin the
level of `κ`. This is the exact residual keeping Gate B conditional.

**Non-vacuity.** `witness_concrete` reuses Stage 1321
`deterministic_witness`: an equilibrium tuple exists at concrete
coordinates (labour `1/4`, compute quantity `1`, output `4`, capitals
`1`) with settlement, simplex and unit-cost price legs. The
identification hypotheses `hμ`, `hσ`, `hκ`, `hlam` are not witnessed
there and remain supplied.

**Status: PARTIAL (COMPOSE, Gate B conditional).** At one tuple,
`m_i` and aggregate saving are derived and `κ_i` is derived as
patience exactly under the named identification, with the scale
non-identification proved in the same statement. This is not an
unconditional derivation of `s`, `κ_i`, `m_i` in the Stage 1024
economy: the tuple, the identification, the distribution coordinate
and the saving-share pin remain supplied or open exactly as tabled,
and firm/issuance/price closure is Milestone 43.
-/

namespace HouseholdClosureFixedPoint

/-- **Headline (COMPOSE, Gate B capstone, PARTIAL).** At one date of
one deterministic equilibrium tuple, the household block closes in the
following exact sense: the Stage 1318 binding package holds; dividend
income `m_i` derived at the tuple enters labour optimality at the
tuple wage and aggregates to the rent bill; aggregate labour is the
labour-map fixed point; each type saves its marginal rate at its own
patience times its derived income and aggregate saving is the
mass-weighted sum of that derived saving, with the spending identity
at derived expenditure and output; under the named identification
hypotheses `par.κ = par.βi` with patience-singleton saving best
responses and patience-weighted successor shares, which also appear
in `stepK … par.κ` form; price, settlement, funding and the capital
successor are consistent at the same tuple; and, as the carried
NEGATIVE, successor shares alone do not identify the weights, by
rescaling. -/
theorem household_closure_fixed_point {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
      (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (t : ℕ) (ht : t < T)
    (hμ : ∀ i, 0 < par.μ i)
    (hσ : par.σ = 1)
    (hκ : par.κ = OwnershipShareMap.weightsOf par)
    (hlam : (eq.eq.sel t).lamUsed
      = GovernanceFeedbackAndAmendment.lamUsed
          (eq.eq.state t).constitution (eq.eq.state t).x) :
    HouseholdOptimalityBinding.Binding par (eq.eq.state t)
        (eq.eq.sel t) ∧
      (∀ i : I, HouseholdPlan.Intra
        (ComputeAugmentedProduction.wageC par.A par.α par.γ
          (eq.eq.state t).K (eq.eq.sel t).L
          (EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L))
        (par.φ i)
        (EndogenousLabourAndHours.dividendIncome par
            (eq.eq.state t).toDynamicState (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) i
          + ComputeAugmentedProduction.wageC par.A par.α par.γ
              (eq.eq.state t).K (eq.eq.sel t).L
              (EndogenousDateConsistency.computeQty par (eq.eq.state t)
                (eq.eq.sel t).L)
            * EndogenousLabourAndHours.hoursOf par
                (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                (EndogenousDateConsistency.computeQty par
                  (eq.eq.state t) (eq.eq.sel t).L) i)
        (EndogenousLabourAndHours.hoursOf par
          (eq.eq.state t).toDynamicState (eq.eq.sel t).L
          (EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L) i)) ∧
      (∑ i, par.μ i * EndogenousLabourAndHours.dividendIncome par
          (eq.eq.state t).toDynamicState (eq.eq.sel t).L
          (EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L) i
        = ComputeAugmentedProduction.rentC par.A par.α par.γ
            (eq.eq.state t).toDynamicState.K (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L)
          * (eq.eq.state t).toDynamicState.K) ∧
      (eq.eq.sel t).L = ∑ i, par.μ i * (eq.eq.state t).ℓ i ∧
      (eq.eq.sel t).L
        = EndogenousLabourAndHours.labourMap par
            (eq.eq.state t).toDynamicState
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) (eq.eq.sel t).L ∧
      (∀ i : I,
        0 ≤ EndogenousIncomeExpenditureSaving.incomeOf par
            (eq.eq.state t).toDynamicState (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) (eq.eq.sel t).D i ∧
        EndogenousIncomeExpenditureSaving.savingOf par
            (eq.eq.state t).toDynamicState (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) (eq.eq.sel t).D
            (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
              (eq.eq.sel t).L) i
          = EndogenousIncomeExpenditureSaving.marginalSavingRate
              (par.βi i)
              (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
                (eq.eq.sel t).L)
            * EndogenousIncomeExpenditureSaving.incomeOf par
                (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                (EndogenousDateConsistency.computeQty par
                  (eq.eq.state t) (eq.eq.sel t).L) (eq.eq.sel t).D i) ∧
      EndogenousDateConsistency.savingsAt par (eq.eq.state t)
          (eq.eq.sel t)
        = ∑ i, par.μ i
            * (EndogenousIncomeExpenditureSaving.marginalSavingRate
                (par.βi i)
                (EndogenousDateConsistency.goodsReturn par
                  (eq.eq.state t) (eq.eq.sel t).L)
              * EndogenousIncomeExpenditureSaving.incomeOf par
                  (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                  (EndogenousDateConsistency.computeQty par
                    (eq.eq.state t) (eq.eq.sel t).L) (eq.eq.sel t).D i) ∧
      0 ≤ EndogenousDateConsistency.savingsAt par (eq.eq.state t)
          (eq.eq.sel t) ∧
      par.θ * EndogenousDateConsistency.expenditureAt par
            (eq.eq.state t) (eq.eq.sel t)
        = par.γ * EndogenousDateConsistency.outputAt par
            (eq.eq.state t) (eq.eq.sel t) ∧
      0 < EndogenousDateConsistency.expenditureAt par (eq.eq.state t)
          (eq.eq.sel t) ∧
      0 < EndogenousDateConsistency.outputAt par (eq.eq.state t)
          (eq.eq.sel t) ∧
      OwnershipShareMap.weightsOf par = par.βi ∧
      (∀ i : I,
        HouseholdBestResponseCorrespondence.savingBR par.σ (par.βi i)
            (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
              (eq.eq.sel t).L)
          = {par.βi i}) ∧
      (eq.eq.state (t + 1)).x
        = OwnershipShareMap.shareSuccessor par
            (eq.eq.state t).constitution (eq.eq.sel t).γi
            (eq.eq.state t).x ∧
      par.κ = par.βi ∧
      (eq.eq.state (t + 1)).x
        = ConstrainedShares.stepK (eq.eq.sel t).γi (eq.eq.sel t).lamUsed
            par.κ (eq.eq.state t).x ∧
      eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a ∧
      DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)
        = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state t) (eq.eq.sel t) ∧
      FirmComputeInvestmentFunding.Funding
        (EndogenousDateConsistency.savingsAt par (eq.eq.state t)
          (eq.eq.sel t))
        (eq.eq.sel t).retained (eq.eq.sel t).alloc
        (DeterministicEndogenousEquilibrium.settlementCash par
          (eq.eq.state t) (eq.eq.sel t)) ∧
      (eq.eq.state (t + 1)).K
        = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
      VotedOwnership.Simplex (eq.eq.state t).x ∧
      ((∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
          ConstrainedShares.saveStep w (eq.eq.state t).x
            = ConstrainedShares.saveStep par.βi (eq.eq.state t).x) ∧
        ∀ c : ℝ, c ≠ 0 →
          ConstrainedShares.saveStep (fun i => c * par.βi i)
              (eq.eq.state t).x
            = ConstrainedShares.saveStep par.βi (eq.eq.state t).x) := by
  obtain ⟨hbind, -, -, -⟩ :=
    HouseholdOptimalityBinding.equilibrium_household_binding par V menu
      b T eq.eq hbK hbKc t ht
  obtain ⟨-, hsettle, hfund, hprice, -, -, hsimplex, hLagg, hLfix,
    -, -, -, -, -, -, hsuccK, -, hsuccX⟩ :=
    DeterministicEndogenousEquilibrium.same_tuple_legs par V menu b T eq
      hbK hbKc t ht
  obtain ⟨hweights, hsavingBR, hsuccShare, hκβ⟩ :=
    HouseholdOptimalityBinding.kappa_pinned par V menu b T eq.eq hbK t ht
      hσ hκ hlam
  have hrent := EndogenousLabourAndHours.dividendIncome_aggregate par
    (eq.eq.state t).toDynamicState (eq.eq.sel t).L
    (EndogenousDateConsistency.computeQty par (eq.eq.state t)
      (eq.eq.sel t).L) hμ hsimplex
  have hsavings : EndogenousDateConsistency.savingsAt par (eq.eq.state t)
        (eq.eq.sel t)
      = ∑ i, par.μ i
          * (EndogenousIncomeExpenditureSaving.marginalSavingRate
              (par.βi i)
              (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
                (eq.eq.sel t).L)
            * EndogenousIncomeExpenditureSaving.incomeOf par
                (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                (EndogenousDateConsistency.computeQty par (eq.eq.state t)
                  (eq.eq.sel t).L) (eq.eq.sel t).D i) := by
    unfold EndogenousDateConsistency.savingsAt
      EndogenousIncomeExpenditureSaving.savingsAgg
    exact Finset.sum_congr rfl
      (fun i _ => congrArg (fun y => par.μ i * y)
        (hbind.income_saving i).2)
  exact ⟨hbind, hbind.labour_intra, hrent, hLagg, hLfix,
    hbind.income_saving, hsavings, hbind.aggregate_saving_nonneg,
    hbind.spending.1, hbind.spending.2.1, hbind.spending.2.2,
    hweights, hsavingBR, hsuccShare, hκβ, hsuccX, hprice, hsettle,
    hfund, hsuccK, hsimplex,
    HouseholdOptimalityBinding.kappa_not_identified_on_path par V menu b
      T eq.eq t ht⟩

/-- **NEGATIVE.** Doubling every patience weight gives a different
weight profile with the same saving step at the tuple's shares:
successor ownership alone does not identify the level of `κ`. -/
theorem kappa_doubling_not_identified_NEGATIVE {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (t : ℕ) (ht : t < T) :
    (fun i => 2 * par.βi i) ≠ par.βi ∧
      ConstrainedShares.saveStep (fun i => 2 * par.βi i)
          (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨fun h => ?_,
    (HouseholdOptimalityBinding.kappa_not_identified_on_path par V menu b
      T eq t ht).2 2 (by norm_num)⟩
  have hi : 2 * par.βi i₀ = par.βi i₀ := congrFun h i₀
  have hβ := V.hβi i₀
  linarith

/-- **Non-vacuity witness.** Stage 1321 `deterministic_witness`
inhabits the equilibrium tuple at concrete coordinates with its
settlement, simplex and unit-cost price legs. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1))
      (sel : EndogenousDateConsistency.DerivedSelection (Fin 1))
      (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
        (P := Unit) par menu b 1),
      eq.eq.state 0 = s0 ∧
      DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state 0) (eq.eq.sel 0)
        = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state 0) (eq.eq.sel 0) ∧
      VotedOwnership.Simplex (eq.eq.state 0).x ∧
      eq.eq.price 0 = JointComputeFactorChoice.unitCost par.q par.a ∧
      sel.L = 1 / 4 ∧
      EndogenousDateConsistency.computeQty par s0 sel.L = 1 ∧
      EndogenousDateConsistency.outputAt par s0 sel = 4 ∧
      s0.K = 1 ∧ s0.Kc = 1 := by
  obtain ⟨par, -, menu, b, s0, sel, eq, hstate0, hsettle, hsimplex,
    hprice, hL, hCqty, hY, hK, hKc⟩ :=
    DeterministicEndogenousEquilibrium.deterministic_witness
  exact ⟨par, menu, b, s0, sel, eq, hstate0, hsettle, hsimplex, hprice,
    hL, hCqty, hY, hK, hKc⟩

end HouseholdClosureFixedPoint

#print axioms HouseholdClosureFixedPoint.household_closure_fixed_point
#print axioms HouseholdClosureFixedPoint.kappa_doubling_not_identified_NEGATIVE
#print axioms HouseholdClosureFixedPoint.witness_concrete
