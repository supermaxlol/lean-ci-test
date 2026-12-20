/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import JointMarketOwnershipBalance1810
import EndogenousFiscalAndLevySystem

/-!
# Government policy-conditioned equilibrium layer
(Stage 1812, Closure E institutional layer)

Status: PARTIAL. Counts unchanged 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL.

Model A only: government policy is specified externally
as a policy vector (tax rate, transfers, public
investment, contestability floor rule), public capital
and reserves are explicit state coordinates, disposable
income is Stage 1803 income less tax plus transfers,
household consumption and saving are the derived
log-regime optimum on disposable income, and the public
budget balances exactly with no interest-bearing borrowing
term: reserve successor is reserve plus tax revenue less
transfers less public investment. Public capital
successor is depreciated public capital plus public
investment. The fiscal balance identity composes Stage
1398 `budget_balance_identity` at the corresponding
fiscal system.

Not claimed: endogenous policy choice by a political or
constitutional mechanism (Model B), firm response to
subsidies or regulation, ESC event recognition dynamics,
or general equilibrium existence under the policy. Policy
here conditions the household and public-budget legs; it
does not yet feed back into Stage 1803 production,
prices, sector entry or ownership successor.

Disclosure, floor rule: `Policy.floorRule` is a declared
policy field only. It is not an operational control in
this stage: no definition below reads it, so changing it
changes no disposable income, saving, consumption, tax
revenue, public balance or public successor. That
inertness is proved as `floorRule_inert_NEGATIVE`. A
declared contestability floor is therefore not evidence
of contestability enforcement, an ownership cap, or a
successor invariant. Recognition of a policy parameter
does not establish its material or institutional effect.

Fiscal translation loss audit: the Stage 1398 bridge is
a partial, lossy translation, not an equivalence of
fiscal systems. It fixes compliance at one, collection
cost, public upkeep, exemption, surcharge, shock and
base erosion at zero, and it carries only aggregate
transfers. Household-level transfer distribution is lost
in the aggregate balance, proved as
`fiscal_aggregate_loss_NEGATIVE`: equal aggregate
transfers give equal public balance while disposable
income differs. Internal consistency of the bridge does
not establish representational adequacy for compliance,
collection, upkeep, exemption, surcharge, shock,
erosion or distributional fiscal reality.
-/

namespace GovernmentPolicyConditioned1812

open ConstructiveDatedEconomy1803
open JointMarketOwnershipBalance1810

variable {I J : Type*} [Fintype I] [Nonempty I]

/-- Government policy vector, Model A specified policy.
Instruments are rules, not derived outcomes. -/
structure Policy (I : Type*) where
  taxRate : ℝ
  transfer : I → ℝ
  publicInvestment : ℝ
  floorRule : ℝ

/-- Public state coordinates: public productive capital
and fiscal reserves. -/
structure PublicState where
  Kg : ℝ
  Rg : ℝ

variable (par : DatedPrimitives I J) (t : ℕ)
  (z : DatedState I) (g : Policy I) (pub : PublicState)

/-- Disposable income: Stage 1803 income less tax at the
policy rate plus the policy transfer. -/
noncomputable def disposableIncome (i : I) : ℝ :=
  (1 - g.taxRate) * income par t z i + g.transfer i

/-- Policy-conditioned saving amount: derived log-regime
rate applied to disposable income. -/
noncomputable def policySaving (i : I) : ℝ :=
  saveRate par i * disposableIncome par t z g i

/-- Policy-conditioned consumption: disposable income
less policy saving. -/
noncomputable def policyConsumption (i : I) : ℝ :=
  disposableIncome par t z g i - policySaving par t z g i

/-- Aggregate tax revenue at the policy rate on Stage
1803 incomes. -/
noncomputable def taxRevenue : ℝ :=
  g.taxRate * ∑ i, income par t z i

/-- Public budget balance: tax revenue less transfers
less public investment. No borrowing term. -/
noncomputable def publicBalance : ℝ :=
  taxRevenue par t z g - (∑ i, g.transfer i)
    - g.publicInvestment

/-- Public successor: depreciated public capital plus
public investment; reserves plus the public balance. -/
noncomputable def publicSuccessor (deltaG : ℝ) :
    PublicState where
  Kg := (1 - deltaG) * pub.Kg + g.publicInvestment
  Rg := pub.Rg + publicBalance par t z g

omit [Nonempty I] in
theorem policy_budget (i : I) :
    policyConsumption par t z g i
        + policySaving par t z g i
      = disposableIncome par t z g i := by
  simp [policyConsumption]

omit [Nonempty I] in
/-- Household optimum on disposable income, composing
Stage 1786 `log_optimum` through the Stage 1803 saving
rate: no feasible consumption-saving split of disposable
income beats the policy-conditioned split in the log
regime. -/
theorem policy_household_optimum (i : I)
    (hbeta : 0 < par.beta i)
    (hy : 0 < disposableIncome par t z g i)
    {R c a : ℝ} (hR : 0 < R) (hc : 0 < c) (ha : 0 < a)
    (hbud : c + a = disposableIncome par t z g i) :
    Real.log c + par.beta i * Real.log (R * a)
      ≤ Real.log (policyConsumption par t z g i)
        + par.beta i
          * Real.log (R * policySaving par t z g i) := by
  have hopt := HouseholdOptimalityDerived.log_optimum
    hbeta hy hR hc ha hbud
  have hcEq : policyConsumption par t z g i
      = disposableIncome par t z g i / (1 + par.beta i) := by
    simp [policyConsumption, policySaving, saveRate]
    field_simp
    ring
  have haEq : policySaving par t z g i
      = par.beta i * disposableIncome par t z g i
        / (1 + par.beta i) := by
    simp [policySaving, saveRate]; ring
  rw [hcEq, haEq]
  exact hopt

omit [Nonempty I] in
/-- Aggregate disposable income identity: total disposable
income is total income less tax revenue plus transfers. -/
theorem aggregate_disposable :
    ∑ i, disposableIncome par t z g i
      = (∑ i, income par t z i) - taxRevenue par t z g
        + ∑ i, g.transfer i := by
  simp [disposableIncome, taxRevenue, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

omit [Nonempty I] in
/-- Public successor accounting: reserve change is the
public balance, and public capital change is public
investment less depreciation. -/
theorem public_successor_accounting (deltaG : ℝ) :
    (publicSuccessor par t z g pub deltaG).Rg - pub.Rg
        = publicBalance par t z g
      ∧ (publicSuccessor par t z g pub deltaG).Kg - pub.Kg
        = g.publicInvestment - deltaG * pub.Kg := by
  constructor <;> simp only [publicSuccessor] <;> ring

omit [Nonempty I] in
/-- Fiscal composition: at the corresponding Stage 1398
fiscal system (full compliance, zero collection cost,
transfers and infrastructure as stated, zero upkeep),
the Stage 1398 budget balance is the public balance
here. Composition with `budget_balance_identity`. -/
theorem fiscal_balance_bridge :
    EndogenousFiscalAndLevySystem.budgetBalance
        { taxBase := ∑ i, income par t z i
          levyRate := g.taxRate
          transfers := ∑ i, g.transfer i
          infrastructureSpending := g.publicInvestment
          publicUpkeep := 0
          reserveStock := pub.Rg
          reserveTarget := pub.Rg
          income1 := 0
          income2 := 0
          exemption := 0
          surchargeBase := 0
          surchargeRate := 0
          output := output par t z
          spendingCapRate := 0
          complianceRate := 1
          collectionCostRate := 0
          shockSize := 0
          baseErosionRate := 0
          minimumReserve := 0
          transferCommitment := ∑ i, g.transfer i }
      = publicBalance par t z g := by
  have h := (EndogenousFiscalAndLevySystem.budget_balance_identity
    { taxBase := ∑ i, income par t z i
      levyRate := g.taxRate
      transfers := ∑ i, g.transfer i
      infrastructureSpending := g.publicInvestment
      publicUpkeep := 0
      reserveStock := pub.Rg
      reserveTarget := pub.Rg
      income1 := 0
      income2 := 0
      exemption := 0
      surchargeBase := 0
      surchargeRate := 0
      output := output par t z
      spendingCapRate := 0
      complianceRate := 1
      collectionCostRate := 0
      shockSize := 0
      baseErosionRate := 0
      minimumReserve := 0
      transferCommitment := ∑ i, g.transfer i }).1
  rw [h]
  simp [EndogenousFiscalAndLevySystem.netRevenue,
    EndogenousFiscalAndLevySystem.netRevenueOf,
    publicBalance, taxRevenue]

omit [Nonempty I] in
/-- Headline PARTIAL policy-conditioned layer: household
budgets and log optimum on disposable income, aggregate
disposable identity and public successor accounting, all at
the same Stage 1803 state and specified policy. Only the log
optimum leg has economic content; the budget, aggregate and
successor legs unfold definitions. The Stage 1398 fiscal
balance bridge is the separate theorem
`fiscal_balance_bridgeCD`, not a conjunct here. Endogenous policy
choice and policy feedback into production, prices and
ownership are not claimed. -/
theorem headline_PARTIAL (deltaG : ℝ)
    (hbeta : ∀ i, 0 < par.beta i)
    (hy : ∀ i, 0 < disposableIncome par t z g i) :
    (∀ i, policyConsumption par t z g i
          + policySaving par t z g i
        = disposableIncome par t z g i)
      ∧ (∀ i, ∀ R c a : ℝ, 0 < R → 0 < c → 0 < a →
          c + a = disposableIncome par t z g i →
          Real.log c + par.beta i * Real.log (R * a)
            ≤ Real.log (policyConsumption par t z g i)
              + par.beta i
                * Real.log (R * policySaving par t z g i))
      ∧ ∑ i, disposableIncome par t z g i
          = (∑ i, income par t z i) - taxRevenue par t z g
            + ∑ i, g.transfer i
      ∧ (publicSuccessor par t z g pub deltaG).Rg - pub.Rg
          = publicBalance par t z g
      ∧ (publicSuccessor par t z g pub deltaG).Kg - pub.Kg
          = g.publicInvestment - deltaG * pub.Kg :=
  ⟨policy_budget par t z g,
    fun i _R _c _a hR hc ha hbud =>
      policy_household_optimum par t z g i (hbeta i) (hy i)
        hR hc ha hbud,
    aggregate_disposable par t z g,
    (public_successor_accounting par t z g pub deltaG).1,
    (public_successor_accounting par t z g pub deltaG).2⟩

/-- Witness policy at the Stage 1810 heterogeneous
witness: tax rate `1 / 5`, transfers `1 / 10` each,
public investment `1 / 4`, floor `1 / 8`. -/
noncomputable def witnessPolicy : Policy (Fin 2) where
  taxRate := 1 / 5
  transfer := fun _ => 1 / 10
  publicInvestment := 1 / 4
  floorRule := 1 / 8

def witnessPublic : PublicState where
  Kg := 2
  Rg := 1

/-- Witness applying the headline itself, with exact tax
revenue and public balance. Total Stage 1810 witness
income is `9 / 4`, so tax revenue is `9 / 20`, transfers
`1 / 5`, public investment `1 / 4`, balance `0`. -/
theorem headline_witness :
    (∀ i, policyConsumption witnessPar1810 0
          witnessState1810 witnessPolicy i
          + policySaving witnessPar1810 0
              witnessState1810 witnessPolicy i
        = disposableIncome witnessPar1810 0
            witnessState1810 witnessPolicy i)
      ∧ taxRevenue witnessPar1810 0 witnessState1810
          witnessPolicy = 9 / 20
      ∧ publicBalance witnessPar1810 0 witnessState1810
          witnessPolicy = 0
      ∧ (publicSuccessor witnessPar1810 0 witnessState1810
            witnessPolicy witnessPublic (1 / 2)).Kg = 5 / 4
      ∧ (publicSuccessor witnessPar1810 0 witnessState1810
            witnessPolicy witnessPublic (1 / 2)).Rg = 1 := by
  have h := headline_PARTIAL witnessPar1810 0
    witnessState1810 witnessPolicy witnessPublic (1 / 2)
    (by intro i; fin_cases i <;> norm_num [witnessPar1810])
    (by intro i; fin_cases i <;>
      norm_num [disposableIncome, income, nonLabourIncome,
        wage, labour, dividend, retained, profit, output,
        Fin.sum_univ_two, witnessPar1810, witnessState1810,
        witnessPolicy])
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [publicSuccessor, publicBalance, taxRevenue,
      income, nonLabourIncome, wage, labour, dividend,
      retained, profit, output, Fin.sum_univ_two,
      witnessPar1810, witnessState1810, witnessPolicy,
      witnessPublic]

/-- NEGATIVE, same policy model with named financing
dropped: zero tax rate with positive transfers and public
investment gives a negative public balance and falling
reserves; no borrowing term rescues the budget identity. -/
theorem unfunded_policy_NEGATIVE :
    publicBalance witnessPar1810 0 witnessState1810
        { witnessPolicy with taxRate := 0 } = -9 / 20
      ∧ (publicSuccessor witnessPar1810 0 witnessState1810
            { witnessPolicy with taxRate := 0 }
            witnessPublic (1 / 2)).Rg = 11 / 20
      ∧ (publicSuccessor witnessPar1810 0 witnessState1810
            { witnessPolicy with taxRate := 0 }
            witnessPublic (1 / 2)).Rg < witnessPublic.Rg := by
  norm_num [publicSuccessor, publicBalance, taxRevenue,
    income, nonLabourIncome, wage, labour, dividend,
    retained, profit, output, Fin.sum_univ_two,
    witnessPar1810, witnessState1810, witnessPolicy,
    witnessPublic]

omit [Nonempty I] in
/-- NEGATIVE, floor rule inert: replacing `floorRule` by
any other value changes no disposable income, policy
saving, policy consumption, tax revenue, public balance
or public successor in this stage. The field is declared,
not operational. It therefore does not enforce a
contestability floor, an ownership cap or a successor
invariant here, however it is set. -/
theorem floorRule_inert_NEGATIVE (r : ℝ) (deltaG : ℝ) :
    (∀ i, disposableIncome par t z
          { g with floorRule := r } i
        = disposableIncome par t z g i)
      ∧ (∀ i, policySaving par t z
            { g with floorRule := r } i
          = policySaving par t z g i)
      ∧ (∀ i, policyConsumption par t z
            { g with floorRule := r } i
          = policyConsumption par t z g i)
      ∧ taxRevenue par t z { g with floorRule := r }
          = taxRevenue par t z g
      ∧ publicBalance par t z { g with floorRule := r }
          = publicBalance par t z g
      ∧ publicSuccessor par t z { g with floorRule := r }
            pub deltaG
          = publicSuccessor par t z g pub deltaG := by
  refine ⟨fun i => rfl, fun i => rfl, fun i => rfl, rfl,
    rfl, rfl⟩

omit [Nonempty I] in
/-- Fiscal aggregate loss, general leg: public balance
depends on transfers only through their aggregate. Two
policies with the same tax rate, same public investment
and equal aggregate transfers have equal public balance,
whatever the household-level distribution. -/
theorem publicBalance_aggregate_only
    (g₁ g₂ : Policy I)
    (htax : g₁.taxRate = g₂.taxRate)
    (hinv : g₁.publicInvestment = g₂.publicInvestment)
    (htr : (∑ i, g₁.transfer i) = ∑ i, g₂.transfer i) :
    publicBalance par t z g₁
      = publicBalance par t z g₂ := by
  simp [publicBalance, taxRevenue, htax, hinv, htr]

/-- NEGATIVE, fiscal translation loss at the witness:
concentrating both transfers on holder `0` leaves the
public balance at `0`, exactly as under equal transfers,
while holder `0` disposable income rises by `1 / 10`.
The aggregate fiscal balance therefore does not identify
the distributional state. The Stage 1398 bridge, which
carries only aggregate transfers and fixes compliance,
collection cost, upkeep, exemption, surcharge, shock and
erosion, is a lossy partial translation, not an
equivalence of fiscal systems. -/
theorem fiscal_aggregate_loss_NEGATIVE :
    publicBalance witnessPar1810 0 witnessState1810
        { witnessPolicy with
          transfer := fun i => if i = 0 then 1 / 5 else 0 }
      = publicBalance witnessPar1810 0 witnessState1810
          witnessPolicy
      ∧ disposableIncome witnessPar1810 0 witnessState1810
            { witnessPolicy with
              transfer := fun i => if i = 0 then 1 / 5 else 0 }
            0
          = disposableIncome witnessPar1810 0
              witnessState1810 witnessPolicy 0 + 1 / 10 := by
  constructor
  · apply publicBalance_aggregate_only
    · rfl
    · rfl
    · norm_num [Fin.sum_univ_two, witnessPolicy]
  · simp only [disposableIncome, witnessPolicy, Fin.isValue, ↓reduceIte]
    ring

end GovernmentPolicyConditioned1812

#print axioms GovernmentPolicyConditioned1812.headline_PARTIAL
#print axioms GovernmentPolicyConditioned1812.headline_witness
#print axioms GovernmentPolicyConditioned1812.unfunded_policy_NEGATIVE
#print axioms GovernmentPolicyConditioned1812.fiscal_balance_bridge
#print axioms GovernmentPolicyConditioned1812.floorRule_inert_NEGATIVE
#print axioms GovernmentPolicyConditioned1812.publicBalance_aggregate_only
#print axioms GovernmentPolicyConditioned1812.fiscal_aggregate_loss_NEGATIVE
