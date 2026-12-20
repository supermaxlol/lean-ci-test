/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalAccessCapstone1864
import InformationPowerAccumulation1868

/-!
# Rule-writing influence (Stage 1869)

Plan objective (Phase I, endogenous rule-making and countervailing
institutions): represent how resources and organizational power
influence rule-making, distinguishing the ability to participate in
rule formation from disproportionate control over it.

The influence weight of a resource profile is organizational
capacity plus information stock plus infrastructure control.
Unconverted wealth is deliberately not a summand: on the plan's
extended converter (Phase H), wealth reaches rule-making only
after conversion into information, infrastructure or organization
(Stages 1865-1868). That exclusion is a theorem here, not a
convention: changing wealth alone, with the other three stocks
fixed, changes no weight, while affordable conversion of wealth
into infrastructure raises weight by exactly the amount spent.
Participation is positive weight; disproportionate control is a
strict majority of the total weight of the five canonical holders.
On the one common path every holder participates, none holds a
majority, and the wealthiest holder (the bank, wealth 10) does not
hold the largest weight (the registry, weight 16 against the
bank's 15, on wealth 2): wealth order and influence order already
differ before any intervention. Formal amendment power is a
separate object again (Stage 1868 `ruleInfluence`): only the rule
authority holds it, whatever the weights say. Participation,
majority control and formal amendment authority are three distinct
relations and none is identified with another.

Overlap audit (exact): Phase H Stage 1865 `ControlResources` /
`canonicalResources` / `convertWealthToInfra` /
`convert_raises_infra`, Stage 1866 `gateCount`, Stage 1867
`accessRent`, Stage 1868 `ruleInfluence` /
`informationPowerAccumulation1868_PARTIAL`, Phase E Stage 1852
`canonical_checks_and_balances`, Phase G Stage 1861
`canonical_institutional_viability` composed in proof terms
(Stage 1864 capstone imported as the A-G composition point).
Earlier repo power results are a different ontology and are not
imported or identified: `ClaimConversionPower.PowerLevels` /
`productive_not_institutional_NEGATIVE` (productive, institutional
and constitutional power levels over supplied reals; the P9
distinction that control over assets is not control over the
system), `GovernanceP9Coordinates.governance_p9_coordinates_PARTIAL`
(governance coordinates over supplied distributions),
`OwnershipPowerAndInfluence.headline` and
`InstitutionalPowerMeasure.institutionalPowerMeasure` (ownership
shares and supplied weights), `PowerConcentration.ratio_step_eq`
(share-ratio dynamics). Bridge only: those results say power
levels and shares need not coincide; this stage counts converted
resource stocks of named institutional holders on the common path.
No earlier L8 module exists in the repo formal tree (searched
2026-12-19); L8 enters at Stage 1870 as a new object, not a reuse.
Superseded index draft `RuleInfluence1869` (batch1869-1876):
0 keep as-is; its topic was assigned from the condensed index,
not the recovered plan.

**Status: PARTIAL.** Weights are stipulated stocks on the canonical
path; how proposals are actually drafted, heard or adopted, and
whether weight predicts adoption, are not modelled (adoption is
Stage 1872, legitimacy of any resulting rule OPEN since Stage
1819/1849). Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- Rule-writing influence weight of a resource profile:
organizational capacity, information stock and infrastructure
control. Wealth is excluded until converted (Phase H converter);
`weight_wealth_invariant` and `convert_raises_weight` make that
exclusion and that conversion exact. -/
def ruleWritingWeight (r : ControlResources) : Nat :=
  r.orgCapacity + r.infoStock + r.infraControl

/-- Wealth alone is not influence: replacing the wealth component
of a profile, with organization, information and infrastructure
fixed, leaves the weight unchanged, for any wealth level. -/
theorem weight_wealth_invariant (r : ControlResources) (w : Nat) :
    ruleWritingWeight ⟨w, r.orgCapacity, r.infoStock,
        r.infraControl⟩ = ruleWritingWeight r := rfl

/-- Affordable conversion of wealth into infrastructure (Stage
1865) raises influence weight by exactly the amount spent: the
wealth-to-influence leg moves only through conversion, and its
size is the spend, not the wealth stock behind it. -/
theorem convert_raises_weight (r : ControlResources) (spend : Nat)
    (h : spend ≤ r.wealth) :
    ruleWritingWeight (convertWealthToInfra r spend) =
      ruleWritingWeight r + spend := by
  have hinfra := convert_raises_infra r spend h
  simp only [convertWealthToInfra, ruleWritingWeight, h,
    ↓reduceIte]
  omega

/-- Total influence weight of the five canonical holders. -/
def totalRuleWritingWeight : Nat :=
  ruleWritingWeight registryResources +
    ruleWritingWeight verifierResources +
    ruleWritingWeight bankResources +
    ruleWritingWeight auditorResources +
    ruleWritingWeight ruleAuthorityResources

/-- Participation in rule formation: positive influence weight.
Every canonical holder participates; participation is not control. -/
abbrev ParticipatesInRuleFormation (i : Institution) : Prop :=
  0 < ruleWritingWeight (canonicalResources i)

/-- Disproportionate control of rule formation: a strict majority
of total canonical weight. Distinct from participation and from
formal amendment authority (Stage 1868 `ruleInfluence`). -/
abbrev DisproportionateRuleControl (i : Institution) : Prop :=
  totalRuleWritingWeight <
    2 * ruleWritingWeight (canonicalResources i)

/-- Headline (PARTIAL as a stage, proved in-model): on the common
path total weight is 64; the registry holds the largest weight
(16) on wealth 2 while the bank holds weight 15 on wealth 10, so
wealth order is not influence order; all five holders participate
and none holds a majority; formal amendment power stays with the
rule authority alone (Stage 1868) under checks and balances
(Stage 1852), and institutional viability stands
(Stage 1861, inside the Phase G capstone of Stage 1864) -- participation without disproportionate control,
on the same path whose recognition, gates, appeal and viability
legs Phases A-G proved. -/
theorem ruleWritingInfluence1869_PARTIAL :
    totalRuleWritingWeight = 64 ∧
      ruleWritingWeight registryResources = 16 ∧
      ruleWritingWeight bankResources = 15 ∧
      bankResources.wealth > registryResources.wealth ∧
      ruleWritingWeight registryResources >
        ruleWritingWeight bankResources ∧
      ParticipatesInRuleFormation registry ∧
      ParticipatesInRuleFormation verifierInst ∧
      ParticipatesInRuleFormation bank ∧
      ParticipatesInRuleFormation auditorInst ∧
      ParticipatesInRuleFormation ruleAuthority ∧
      ¬ DisproportionateRuleControl registry ∧
      ¬ DisproportionateRuleControl verifierInst ∧
      ¬ DisproportionateRuleControl bank ∧
      ¬ DisproportionateRuleControl auditorInst ∧
      ¬ DisproportionateRuleControl ruleAuthority ∧
      ruleInfluence ruleAuthority = 1 ∧
      ruleInfluence bank = 0 ∧
      ruleInfluence registry = 0 ∧
      ChecksAndBalances canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 ∧
      InstitutionalViability canonicalInstitutionalState := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    informationPowerAccumulation1868_PARTIAL.2.2.2.2.2.2.2.2.2.1,
    informationPowerAccumulation1868_PARTIAL.2.2.2.2.2.2.2.2.2.2.1,
    informationPowerAccumulation1868_PARTIAL.2.2.2.2.2.2.2.2.2.2.2,
    canonical_checks_and_balances.1,
    canonical_institutional_viability⟩

/-- Witness (Test A): the bank converts 4 of its 10 wealth into
infrastructure (Stage 1865) and its weight rises 15 to 19 by the
conversion theorem, still short of a majority of the new total
68; the registry accumulates information (Stage 1868) and its
weight rises with its stock. Influence moves through the Phase H
legs, applied, not merely defined. -/
theorem witness_1869 :
    ruleWritingWeight (convertWealthToInfra bankResources 4) =
        ruleWritingWeight bankResources + 4 ∧
      ruleWritingWeight (convertWealthToInfra bankResources 4) =
        19 ∧
      2 * ruleWritingWeight
          (convertWealthToInfra bankResources 4) <
        totalRuleWritingWeight + 4 ∧
      ruleWritingWeight
          (accumulateSteps registryResources 3 1 5) = 26 ∧
      gateCount canonicalGateControl bank = 2 ∧
      accessRent canonicalFinancingGateEconomics = 12 := by
  refine ⟨convert_raises_weight bankResources 4 (by decide),
    by decide, by decide, by decide,
    informationPowerAccumulation1868_PARTIAL.2.1,
    informationPowerAccumulation1868_PARTIAL.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses: conversion, then
dispersion). A profile with wealth 100 and no organization,
information or infrastructure has weight 0: unconverted wealth
does not participate, however large. And dispersion is
load-bearing: a profile concentrating organization and
information at 40 each holds weight 80, a strict majority over
the canonical total 64, so disproportionate control is possible
in this model exactly when converted stocks concentrate -- the
headline's no-majority leg is a fact about the canonical
distribution, not a definitional guarantee. -/
theorem wealth_without_conversion_NEGATIVE :
    ruleWritingWeight ⟨100, 0, 0, 0⟩ = 0 ∧
      (⟨100, 0, 0, 0⟩ : ControlResources).wealth >
        bankResources.wealth ∧
      ruleWritingWeight ⟨0, 40, 40, 0⟩ = 80 ∧
      totalRuleWritingWeight <
        2 * ruleWritingWeight ⟨0, 40, 40, 0⟩ ∧
      ¬ DisproportionateRuleControl bank := by
  refine ⟨by decide, by decide, by decide, by decide,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

-- Hollow audit (Test D): weight is neither the wealth field nor
-- formal amendment power renamed. Wealth and weight order the
-- registry and bank oppositely; the registry's weight 16 carries
-- zero amendment assignments while the rule authority's weight 12
-- carries the one assignment; equal weights hide opposite
-- compositions.
theorem weight_not_wealth_or_amendment_hollow :
    bankResources.wealth > registryResources.wealth ∧
      ruleWritingWeight bankResources <
        ruleWritingWeight registryResources ∧
      ruleWritingWeight registryResources = 16 ∧
      ruleInfluence registry = 0 ∧
      ruleWritingWeight ruleAuthorityResources = 12 ∧
      ruleInfluence ruleAuthority = 1 ∧
      ruleWritingWeight ⟨0, 16, 0, 0⟩ =
        ruleWritingWeight registryResources ∧
      (⟨0, 16, 0, 0⟩ : ControlResources).infoStock ≠
        registryResources.infoStock := by
  refine ⟨by decide, by decide, by decide,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by decide,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.weight_wealth_invariant
#print axioms InstitutionalAccessControl.convert_raises_weight
#print axioms InstitutionalAccessControl.ruleWritingInfluence1869_PARTIAL
#print axioms InstitutionalAccessControl.witness_1869
#print axioms InstitutionalAccessControl.wealth_without_conversion_NEGATIVE
#print axioms InstitutionalAccessControl.weight_not_wealth_or_amendment_hollow
