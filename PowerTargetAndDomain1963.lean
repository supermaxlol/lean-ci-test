/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ActorCollectiveAgency1962

/-!
# Power target and domain (Stage 1963, Wave I)

Plan: define the target, object and domain of an exercise of
power. The 16 domains are the provisional taxonomy of Part I
(four families of four), formalised here as one type; the
cross-cutting mechanisms are a separate type, so what is
controlled (domain) is never confused with how control is
exercised (mechanism), and neither is the target object.

Overlap audit (exact): composes Stage 1961 `PowerObject`/
`objectKind`, Stage 1962 `Agent`/`bankAgent`/`farmerAgent`.
Name collision recorded: Stage 1845 `Power` (nine pipeline
functions) is not `PowerDomain`; a bridge in Stage 1968 maps
pipeline functions into domains without identifying the types.
No earlier module defines the 16 domains or the 12 mechanisms.

**Status: PARTIAL.** Taxonomy is provisional by plan: domains
may split, merge or be reclassified; no exhaustiveness or
mutual-exclusivity claim. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace PowerArchitecture

open InstitutionalAccessControl

/-- The provisional 16 power domains (Part I, in plan order). -/
inductive PowerDomain where
  | productive
  | ownership
  | financial
  | infrastructural
  | observational
  | epistemic
  | classificatory
  | verification
  | legalContractual
  | constitutionalRulemaking
  | enforcementCoercion
  | organisationalCoordination
  | agendaAttention
  | culturalNormative
  | biopoliticalPopulation
  | temporalOptionSetting
  deriving DecidableEq, Repr

/-- The four domain families of Part I. -/
inductive DomainFamily where
  | materialEconomic
  | informationalEpistemic
  | institutionalPolitical
  | socialTemporal
  deriving DecidableEq, Repr

/-- Family of each domain, computed constructor by constructor. -/
def domainFamily : PowerDomain → DomainFamily
  | PowerDomain.productive => DomainFamily.materialEconomic
  | PowerDomain.ownership => DomainFamily.materialEconomic
  | PowerDomain.financial => DomainFamily.materialEconomic
  | PowerDomain.infrastructural => DomainFamily.materialEconomic
  | PowerDomain.observational => DomainFamily.informationalEpistemic
  | PowerDomain.epistemic => DomainFamily.informationalEpistemic
  | PowerDomain.classificatory => DomainFamily.informationalEpistemic
  | PowerDomain.verification => DomainFamily.informationalEpistemic
  | PowerDomain.legalContractual => DomainFamily.institutionalPolitical
  | PowerDomain.constitutionalRulemaking =>
      DomainFamily.institutionalPolitical
  | PowerDomain.enforcementCoercion =>
      DomainFamily.institutionalPolitical
  | PowerDomain.organisationalCoordination =>
      DomainFamily.institutionalPolitical
  | PowerDomain.agendaAttention => DomainFamily.socialTemporal
  | PowerDomain.culturalNormative => DomainFamily.socialTemporal
  | PowerDomain.biopoliticalPopulation => DomainFamily.socialTemporal
  | PowerDomain.temporalOptionSetting => DomainFamily.socialTemporal

/-- All 16 domains, each exactly once. -/
def allDomains : List PowerDomain :=
  [PowerDomain.productive, PowerDomain.ownership,
    PowerDomain.financial, PowerDomain.infrastructural,
    PowerDomain.observational, PowerDomain.epistemic,
    PowerDomain.classificatory, PowerDomain.verification,
    PowerDomain.legalContractual,
    PowerDomain.constitutionalRulemaking,
    PowerDomain.enforcementCoercion,
    PowerDomain.organisationalCoordination,
    PowerDomain.agendaAttention, PowerDomain.culturalNormative,
    PowerDomain.biopoliticalPopulation,
    PowerDomain.temporalOptionSetting]

/-- Cross-cutting mechanisms (Part I): how control is exercised,
separate from the domain controlled. -/
inductive PowerMechanism where
  | ownershipControl
  | dependencyWithholding
  | incentivesRewards
  | coercionSanctions
  | surveillanceAsymmetry
  | gatekeepingExclusion
  | standardSettingClassification
  | agendaPersuasion
  | coordinationOrganisation
  | delegationAuthorization
  | legitimisationNorms
  | temporalPressureForeclosure
  deriving DecidableEq, Repr

/-- A power relation specification: holder agent, target object,
domain and mechanism as four separate coordinates. This is the
wave's `PowerRelation` object named in Part V; no earlier
compiled module defines one. -/
structure PowerRelation where
  holder : Agent
  target : PowerObject
  domain : PowerDomain
  mechanism : PowerMechanism
  deriving DecidableEq, Repr

/-- Canonical relation: the bank's financial gatekeeping over the
farmer, on the common path. -/
def bankFinanceRelation : PowerRelation :=
  ⟨bankAgent, farmerObj, PowerDomain.financial,
    PowerMechanism.gatekeepingExclusion⟩

/-- Headline (PARTIAL as a stage): 16 domains in four families,
the canonical relation's four coordinates are as specified, and
the same holder and target under a different domain or mechanism
is a different relation. -/
theorem power_target_domain1963_PARTIAL :
    allDomains.length = 16 ∧
      domainFamily PowerDomain.financial =
        DomainFamily.materialEconomic ∧
      domainFamily PowerDomain.classificatory =
        DomainFamily.informationalEpistemic ∧
      bankFinanceRelation.holder = bankAgent ∧
      bankFinanceRelation.target = farmerObj ∧
      bankFinanceRelation.domain = PowerDomain.financial ∧
      bankFinanceRelation ≠
        ⟨bankAgent, farmerObj, PowerDomain.classificatory,
          PowerMechanism.gatekeepingExclusion⟩ ∧
      bankFinanceRelation ≠
        ⟨bankAgent, farmerObj, PowerDomain.financial,
          PowerMechanism.incentivesRewards⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- Witness (Test A): applies the headline; the farmer's
productive relation over the herd is a second relation on the
same path, in a different family position than classification. -/
theorem witness_1963 :
    (⟨farmerAgent, herdObj, PowerDomain.productive,
        PowerMechanism.ownershipControl⟩ : PowerRelation).domain =
      PowerDomain.productive ∧
      objectKind herdObj = PowerObjectKind.resourceKind ∧
      allDomains.length = 16 :=
  ⟨rfl, power_object_ontology1961_PARTIAL.2.1,
    power_target_domain1963_PARTIAL.1⟩

/-- NEGATIVE (Test B, dropped leg: domain). Same model, same
holder, target and mechanism: dropping the domain coordinate
would identify financial gatekeeping with classificatory
gatekeeping; retained, they differ, and domain does not
determine mechanism. -/
theorem domain_drop_NEGATIVE :
    (⟨bankAgent, farmerObj, PowerDomain.financial,
        PowerMechanism.gatekeepingExclusion⟩ : PowerRelation) ≠
      ⟨bankAgent, farmerObj, PowerDomain.classificatory,
        PowerMechanism.gatekeepingExclusion⟩ ∧
      PowerDomain.financial ≠ PowerDomain.classificatory ∧
      domainFamily PowerDomain.financial ≠
        domainFamily PowerDomain.classificatory := by
  exact ⟨by decide, by decide, by decide⟩

/-- Hollow audit (Test D): relation identity is computed from
all four coordinates; changing holder alone changes it. -/
theorem relation_not_supplied_hollow :
    bankFinanceRelation ≠
      ⟨farmerAgent, farmerObj, PowerDomain.financial,
        PowerMechanism.gatekeepingExclusion⟩ ∧
      bankFinanceRelation ≠
        ⟨bankAgent, herdObj, PowerDomain.financial,
          PowerMechanism.gatekeepingExclusion⟩ := by
  exact ⟨by decide, by decide⟩

#print axioms PowerArchitecture.power_target_domain1963_PARTIAL
#print axioms PowerArchitecture.domain_drop_NEGATIVE
#print axioms PowerArchitecture.witness_1963

end PowerArchitecture
