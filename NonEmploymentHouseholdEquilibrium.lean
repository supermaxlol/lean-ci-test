/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import HouseholdOptimalityBinding

/-!
# Non-employment household equilibrium (Stage 1430)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1430: establish
household consumption and saving equilibrium without employment
income. The household's wealth is its ownership share of profit;
demand is the Stage 250 Cobb--Douglas form.

**Results.**

* `budget_exhausted_without_wages`: expenditure at Cobb--Douglas
  demand exhausts ownership wealth exactly.
* `demand_proportional_to_share`: demand for each good is the
  ownership share of demand at full profit.
* `expenditure_saving_split`: splitting ownership income into a saved
  fraction and the rest exhausts income, both parts non-negative at a
  saving rate in `[0, 1]` and non-negative income.
* `assetless_consumes_nothing_NEGATIVE` (NEGATIVE): zero labour income
  and zero ownership give zero demand for every good, at any prices.
* `witness_concrete`: share `1/4` of profit `80` is wealth `20`;
  equal taste weights at prices `1` and `2` demand `10` and `5`,
  expenditure `20`.

**Supplied:** taste weights, prices, ownership share, profit, saving
rate.
**Derived:** budget exhaustion, share proportionality, the
consumption/saving split, the NEGATIVE and the witness arithmetic.

**Built on.** `OwnershipDistribution.cdDemand`, `cd_budget`,
`pure_capital_consumption`, `assetless_no_labour_zero` (Stage 250),
cited as proved there.

**Status: PARTIAL.** A one-period stated-demand household equilibrium
is proved as stated. Not yet joined: optimisation deriving the demand
form, intertemporal saving motive, price formation (1431), uncertainty,
subsistence constraints.

**Not claimed.** No claim that households optimise this way, that
prices take supplied values, or that ownership income suffices for
subsistence.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`HouseholdOptimalityBinding.equilibrium_household_binding`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace NonEmploymentHouseholdEquilibrium

noncomputable section

open Finset

variable {S : Type*} [Fintype S]

/-- Ownership wealth of a household with no labour income. -/
def ownershipWealth (share profit : ℝ) : ℝ := share * profit

theorem budget_exhausted_without_wages (weight price : S → ℝ)
    (share profit : ℝ) (hp : ∀ s, price s ≠ 0)
    (hw : ∑ s, weight s = 1) :
    ∑ s, price s *
        OwnershipDistribution.cdDemand weight price
          (ownershipWealth share profit) s =
      ownershipWealth share profit :=
  OwnershipDistribution.cd_budget weight price
    (ownershipWealth share profit) hp hw

theorem demand_proportional_to_share (weight price : S → ℝ)
    (share profit : ℝ) (s : S) :
    OwnershipDistribution.cdDemand weight price
        (ownershipWealth share profit) s =
      share * OwnershipDistribution.cdDemand weight price profit s :=
  OwnershipDistribution.pure_capital_consumption weight price share profit s

theorem expenditure_saving_split (share profit rate : ℝ)
    (h0 : 0 ≤ rate) (h1 : rate ≤ 1)
    (hinc : 0 ≤ ownershipWealth share profit) :
    (1 - rate) * ownershipWealth share profit +
        rate * ownershipWealth share profit =
      ownershipWealth share profit ∧
    0 ≤ rate * ownershipWealth share profit ∧
    0 ≤ (1 - rate) * ownershipWealth share profit := by
  refine ⟨by ring, mul_nonneg h0 hinc, mul_nonneg (by linarith) hinc⟩

/-- NEGATIVE: no wages and no ownership means no demand at all. -/
theorem assetless_consumes_nothing_NEGATIVE {H : Type*} [Fintype H]
    (weight price : S → ℝ) (labour share : H → ℝ) (profit : ℝ) (h : H)
    (hL : labour h = 0) (h0 : share h = 0) (s : S) :
    OwnershipDistribution.cdDemand weight price
        (OwnershipDistribution.wealth labour share profit h) s = 0 :=
  OwnershipDistribution.assetless_no_labour_zero weight price labour share
    profit h hL h0 s

theorem witness_concrete :
    ownershipWealth (1 / 4) 80 = 20 ∧
    OwnershipDistribution.cdDemand ![1 / 2, 1 / 2] ![1, 2] 20 0 = 10 ∧
    OwnershipDistribution.cdDemand ![1 / 2, 1 / 2] ![1, 2] 20 1 = 5 ∧
    (1 : ℝ) * 10 + 2 * 5 = 20 := by
  refine ⟨by norm_num [ownershipWealth], ?_, ?_, by norm_num⟩ <;>
    norm_num [OwnershipDistribution.cdDemand]

end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `HouseholdOptimalityBinding.equilibrium_household_binding`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {I : Type*} {κ : Type*} {J : Type*}
  {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J]
  [inst_4 : Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J),
  DynamicComputeEquilibriumState.ParamsValid par →
    ∀ (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
      (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium par menu b T),
      0 < b.Kmin →
        0 ≤ b.Kcmin →
          ∀ t < T,
            HouseholdOptimalityBinding.Binding par (eq.state t) (eq.sel t) ∧
              eq.price t = JointComputeFactorChoice.unitCost par.q par.a ∧
                (eq.state (t + 1)).x = ConstrainedShares.stepK (eq.sel t).γi (eq.sel t).lamUsed par.κ (eq.state t).x ∧
                  (t + 1 < T → ∑ i, par.μ i * (eq.state (t + 1)).ℓ i = (eq.sel (t + 1)).L) :=
  @HouseholdOptimalityBinding.equilibrium_household_binding
#print axioms NonEmploymentHouseholdEquilibrium.headline_bridge

end NonEmploymentHouseholdEquilibrium

#print axioms NonEmploymentHouseholdEquilibrium.budget_exhausted_without_wages
#print axioms NonEmploymentHouseholdEquilibrium.demand_proportional_to_share
#print axioms NonEmploymentHouseholdEquilibrium.expenditure_saving_split
#print axioms NonEmploymentHouseholdEquilibrium.assetless_consumes_nothing_NEGATIVE
#print axioms NonEmploymentHouseholdEquilibrium.witness_concrete
