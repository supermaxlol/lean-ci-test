/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MaterialPowerConversion1975

/-!
# Material power capstone (Stage 1976, Wave II)

Plan: integrate production, ownership, financial and
infrastructural power. One enterprise on one path: the
registry holds full title and majority residual and income
claims on machinery whose feasible output is 2; the bank
finances it under a limit below its wealth, operates it
with an active veto, controls the market platform it is
excluded from, and converts financing control into
influence because the registry has no alternative
financier; the verifier's compute and the rule authority's
energy are essential facilities the registry may use but
does not control. Ownership is not effective control, and
resource control becomes influence only under the Stage
1975 conditions.

Overlap audit (exact): Stages 1969-1975 composed by their
headline theorems over the same assets, agents and
contracts (Part V); Stage 1811 witness output and Stage
1865 resource incomparability enter through Stage 1969;
Stages 1866-1867 gate concentration and access rent enter
through Stages 1971-1972. Nothing is redefined here. Wave
I 1968 is composed through Stage 1969's import of
`PowerTaxonomyCapstone1968` (rewire 7.1 done; taxonomy legs
against `PowerDomain`). ESC 1953-1960 terms remain
stipulated: the ESC schema has no rights-share or
credit-limit fields, so derivation stays OPEN named.

**Status: PARTIAL (conditional).** The integration is
proved in-model on stipulated terms; empirical material
power, legitimacy of the arrangement, cross-domain
conversion (Wave VI), concentration (Wave VII) and
countervailing design (Wave IX) are OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl PowerArchitecture

/-- Headline capstone (PARTIAL as a stage, proved
in-model): the four material domains of the sixteen-domain
taxonomy are formalised on one path -- productive capacity
and feasible output (1969), rights-separated ownership
(1970), financing terms and gate (1971), essential
infrastructure access and exclusion (1972), critical
dependency (1973), title without effective control and
control without title (1974), and conversion of financing
control into influence only under its conditions (1975). -/
theorem materialPowerCapstone1976_PARTIAL :
    allDomains.length = 16 ∧
      materialDomains.length = 4 ∧
      maxFeasibleOutput machineryCapacity = 2 ∧
      FeasibleOutput machineryCapacity 2 ∧
      registryMachineryClaim.residualShare +
          bankMachineryClaim.residualShare = 1000 ∧
      MajorityControl bankMachineryClaim ∧
      ¬ MajorityControl registryMachineryClaim ∧
      approvedFinancing canonicalFinancingTerms 5 = 5 ∧
      approvedFinancing canonicalFinancingTerms 6 = 0 ∧
      HasAccess computeControl registry ∧
      ¬ HasAccess platformControl registry ∧
      CriticalDependency financingDependency ∧
      ¬ CriticalDependency platformDependency ∧
      HasTitle canonicalControlArrangement registry ∧
      ¬ EffectiveControl canonicalControlArrangement
          registry ∧
      EffectiveControl canonicalControlArrangement bank ∧
      ConvertsToInfluence bankFinancingConversion ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity true = 0 ∧
      ¬ ConvertsToInfluence registryOverBankConversion := by
  exact ⟨productivePower1969_canonical_check_PARTIAL.1,
    productivePower1969_canonical_check_PARTIAL.2.1,
    productivePower1969_canonical_check_PARTIAL.2.2.1,
    witness_1969.1,
    ownershipPower1970_canonical_check_PARTIAL.2.1,
    ownershipPower1970_canonical_check_PARTIAL.2.2.2.2.2.2.1,
    ownershipPower1970_canonical_check_PARTIAL.2.2.2.2.2.2.2,
    witness_1971.1, witness_1971.2.1,
    infrastructuralPower1972_canonical_check_PARTIAL.2.2.2.1,
    infrastructuralPower1972_canonical_check_PARTIAL.2.2.2.2.2.1,
    materialDependency1973_canonical_check_PARTIAL.1,
    materialDependency1973_canonical_check_PARTIAL.2.2.2.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.2.1,
    materialPowerConversion1975_canonical_check_PARTIAL.1,
    materialPowerConversion1975_canonical_check_PARTIAL.2.1,
    materialPowerConversion1975_canonical_check_PARTIAL.2.2.2.1⟩

/-- Witness (Test A): the capstone applied to the canonical
enterprise as a counterfactual pair -- supplied, the
machinery produces 2 and the registry draws its income
entitlement; financing withheld, production is 0 while
title and claims are unchanged. -/
theorem witness_1976 :
    outputUnderConversion bankFinancingConversion
        machineryCapacity false = 2 ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity true = 0 ∧
      incomeEntitlement registryMachineryClaim 10 = 6000 ∧
      HasTitle canonicalControlArrangement registry ∧
      operableOutput platformControl machineryCapacity
          registry = 0 := by
  exact ⟨witness_1975.1, witness_1975.2.1, witness_1970.1,
    materialPowerCapstone1976_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    witness_1972.2.1⟩

/-- NEGATIVE (Test B, leg dropped: no alternative). Add one
alternative financier and the conversion leg fails while
every ownership, title and capacity leg stands unchanged:
the capstone's influence conclusion depends on the
dependency structure, not on the asset or its owner. -/
theorem capstone_alternative_leg_drop_NEGATIVE :
    outputUnderConversion
          { bankFinancingConversion with
            noAlternative := false }
          machineryCapacity true = 2 ∧
      HasTitle canonicalControlArrangement registry ∧
      ¬ EffectiveControl canonicalControlArrangement
          registry ∧
      maxFeasibleOutput machineryCapacity = 2 ∧
      ¬ CriticalDependency
          { financingDependency with alternatives := 1 } := by
  exact ⟨conversion_condition_dropped_NEGATIVE.2.1,
    materialPowerCapstone1976_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    materialPowerCapstone1976_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    productivePower1969_canonical_check_PARTIAL.2.2.1,
    alternative_breaks_criticality_NEGATIVE.1⟩

/-- Hollow audit (Test D): the capstone is not a supplied
package. Changing only the operator and veto fields flips
the control leg to the title holder while title, claims,
financing and capacity are untouched, so each leg is
computed from its own conditions. -/
theorem capstone_not_supplied_hollow :
    ¬ EffectiveControl canonicalControlArrangement
        registry ∧
      EffectiveControl
        { canonicalControlArrangement with
          operator := registry, vetoActive := false }
        registry ∧
      canonicalControlArrangement.titleHolder = registry ∧
      approvedFinancing canonicalFinancingTerms 6 = 0 := by
  exact ⟨materialPowerCapstone1976_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    title_operation_veto_NEGATIVE.2, rfl, witness_1971.2.1⟩

#print axioms MaterialPower.materialPowerCapstone1976_PARTIAL
#print axioms MaterialPower.capstone_alternative_leg_drop_NEGATIVE
#print axioms MaterialPower.witness_1976

end MaterialPower
