/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Post-wage joint-equilibrium regime (Stage 1662)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1662: `PostWageJointEquilibriumRegime`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: special-case identification only. The
post-wage economics already exists in drafts 1441
`PostWageGeneralEquilibrium`, 1446
`PostWageDynamicEquilibriumCapstone`, 1498 and 1604
`PostWageDistributionalReproduction` (names only; the first two are
flagged duplicate capstones in their own audit, and none is imported
here), and draft Stage 1427 `HouseholdIncomeWithoutWages` with
`income_zero_wage` (a draft, cited by name only and not imported).
This file adds no new post-wage economics. It identifies the
post-wage/autonomous-capital regime as the restriction of the joint
income/wealth coordinates to labour share `lam = 0` and labour income
`L h = 0`, read off the formal base those drafts themselves compose:
Stage 251 `AutomationOwnership` and Stage 250
`OwnershipDistribution`. Nothing is redefined.

**Headline.** `post_wage_regime_restriction` composes, inside its
proof, the Stage 251 income definition at `lam = 0` (income is
exactly the ownership share of revenue, `θ h * R`),
`AutomationOwnership.income_total` (total household income is still
`R` at `lam = 0`: automation changes who receives purchasing power,
not how much there is), `AutomationOwnership.income_floor` (an
ownership floor `m ≤ θ h` becomes the income floor `m * R` once the
wage term is gone), the Stage 250 wealth definition at `L h = 0`
(wealth is exactly `θ h * π`) and
`OwnershipDistribution.pure_capital_consumption` (consumption demand
is the ownership share of aggregate demand). The wage coordinate is
not replaced by anything automatic: what remains is precisely the
ownership claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Wage shares `wsh`, ownership shares `θ` (each summing to `1`), revenue `R`, ownership floor `m` | Supplied; `θ` is not derived from issuance/saving here (Stages 1638--1646) |
| Labour incomes `L` with `L h = 0`, profit `π`, Cobb--Douglas weights `α`, prices `p` | Supplied; the restriction `lam = 0`, `L h = 0` is imposed, not derived from automation choice (drafts 1417--1446) |
| Income at `lam = 0` equals `θ h * R` per household | Derived (Stage 251 income definition at the restriction) |
| Total income at `lam = 0` equals `R` | Derived (Stage 251 `income_total`) |
| Income floor `m * R` from ownership floor `m` | Derived (Stage 251 `income_floor` at `lam = 0`) |
| Wealth at `L h = 0` equals `θ h * π`; demand is `θ h` times aggregate demand | Derived (Stage 250 wealth definition; `pure_capital_consumption`) |
| Derivation of `lam = 0` itself, of `θ`, `R`, `π` or prices at a joint fixed point; transfers/rent replacing wages | Not claimed; drafts 1417--1466 and Stage 1656 |

**NEGATIVE.** `assetless_post_wage_zero_income_NEGATIVE`: at
`lam = 0` a household with no ownership share receives exactly zero
income however large revenue `R > 0` is, by Stage 251
`assetless_income`. Production alone creates no household claim in
the post-wage regime; without the ownership coordinate the joint
tuple assigns the assetless household nothing. This is the formal
counterpart of draft Stage 1427's `no_claims_no_income_NEGATIVE`,
stated here from the formal base only.

**Non-vacuity.** `witness_concrete`: two households with equal wage
and ownership shares at revenue `100` each receive income `50` at
`lam = 0`, totalling `100`, so the restricted regime is inhabited at
concrete coordinates with positive ownership income.

**Status: PARTIAL (BRIDGE).** The restriction identification is
proved as stated from the named formal theorems. This is not a
post-wage equilibrium existence theorem and not the joint fixed
point: the labour share, ownership distribution, revenue and prices
remain supplied exactly as tabled above.
-/

namespace PostWageJointEquilibriumRegime

/-- **Headline (BRIDGE).** The post-wage regime as a restriction of
the joint coordinates: at labour share `0` income is the ownership
share of revenue, total income is unchanged, an ownership floor is
an income floor, and at zero labour income wealth and consumption
demand are exactly the ownership share of profit and of aggregate
demand. -/
theorem post_wage_regime_restriction
    {H S : Type*} [Fintype H] [Fintype S]
    (wsh θ L : H → ℝ) (R m π : ℝ) (α p : S → ℝ)
    (hwsum : ∑ h, wsh h = 1) (hθsum : ∑ h, θ h = 1)
    (hR : 0 ≤ R) (hfloor : ∀ h, m ≤ θ h)
    (hw0 : ∀ h, 0 ≤ wsh h) (hL : ∀ h, L h = 0) :
    (∀ h, AutomationOwnership.income wsh θ R 0 h = θ h * R) ∧
    (∑ h, AutomationOwnership.income wsh θ R 0 h = R) ∧
    (∀ h, m * R ≤ AutomationOwnership.income wsh θ R 0 h) ∧
    (∀ h, OwnershipDistribution.wealth L θ π h = θ h * π) ∧
    (∀ h s, OwnershipDistribution.cdDemand α p
        (OwnershipDistribution.wealth L θ π h) s =
      θ h * OwnershipDistribution.cdDemand α p π s) := by
  refine ⟨by
      intro h
      simp [AutomationOwnership.income],
    AutomationOwnership.income_total wsh θ R 0 hwsum hθsum,
    by
      intro h
      have h1 := AutomationOwnership.income_floor wsh θ R 0 m h
        le_rfl zero_le_one (hw0 h) hR (hfloor h)
      simpa using h1,
    by
      intro h
      simp [OwnershipDistribution.wealth, hL h],
    by
      intro h s
      have hwealth : OwnershipDistribution.wealth L θ π h = θ h * π := by
        simp [OwnershipDistribution.wealth, hL h]
      rw [hwealth]
      exact OwnershipDistribution.pure_capital_consumption α p (θ h) π s⟩

/-- **NEGATIVE.** In the post-wage restriction an assetless household
receives zero income at any positive revenue: autonomous production
creates no claim by itself (Stage 251 `assetless_income` at
`lam = 0`). -/
theorem assetless_post_wage_zero_income_NEGATIVE
    {H : Type*} [Fintype H]
    (wsh θ : H → ℝ) (R : ℝ) (h : H) (hR : 0 < R) (h0 : θ h = 0) :
    AutomationOwnership.income wsh θ R 0 h = 0 ∧
    AutomationOwnership.income wsh θ R 0 h < R := by
  have heq : AutomationOwnership.income wsh θ R 0 h = 0 := by
    rw [AutomationOwnership.assetless_income wsh θ R 0 h h0]
    ring
  exact ⟨heq, by rw [heq]; exact hR⟩

/-- **Non-vacuity witness.** Equal shares at revenue `100`: each
household's post-wage income is `50` and total income is `100`. -/
theorem witness_concrete :
    AutomationOwnership.income ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] 100 0 0 =
        50 ∧
    ∑ h, AutomationOwnership.income ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]
        100 0 h = 100 := by
  constructor
  · norm_num [AutomationOwnership.income]
  · norm_num [AutomationOwnership.income, Fin.sum_univ_two]

end PostWageJointEquilibriumRegime

#print axioms PostWageJointEquilibriumRegime.post_wage_regime_restriction
#print axioms
  PostWageJointEquilibriumRegime.assetless_post_wage_zero_income_NEGATIVE
#print axioms PostWageJointEquilibriumRegime.witness_concrete
