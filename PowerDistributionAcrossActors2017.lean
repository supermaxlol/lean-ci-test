/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import TemporalOptionSettingPower1996
import InstitutionalAccessCapstone1864
import InstitutionalPowerCapstone1992
import PowerConversionCapstone2008
import PowerNetworkCapstone2016

/-!
# Power distribution across actors (Stage 2017, Wave VIII)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave VIII
2017-2024, read verbatim entire with ROIE_SPECIFICATION.md):
represent differences between individuals, firms,
institutions and populations. Wave objective: determine how
power distribution affects the feasible futures of
individuals, groups and populations. Item-by-item: 2017
distribution across actors, 2018 within-group and
between-group power, 2019 capability versus formal rights,
2020 individual feasible option set
Omega = f(W, R, C, A, H, T), 2021 option expansion and
foreclosure, 2022 intergenerational transmission, 2023
population and cohort outcomes preserving differences, 2024
distribution and viability capstone. Core theorem target:
a policy can preserve aggregate productive output while
reducing the feasible option sets of some populations, so
aggregate output is insufficient for institutional
viability (plan Wave VIII; OWRV link, Part V). Part V:
shared canonical objects only -- the same `Actor`, `farmer`,
herd claim, rulebook and institutional state as Stages
1813-1996; no second identity, gate, contract or authority
system. Part VII: witness, dropped-hypothesis NEGATIVE,
composition and hollow audit per stage; aggregate output
can be preserved while populations lose future options,
and a legal right does not imply practical capacity.

Overlap audit (exact): reuses Stage 1996
`TemporalHousehold`/`CanWait`/`FeasibleOptions` and its
headline (temporal leg, bridged in Stage 2020, not
redefined), Stages 1861-1864 institutional viability
(`InstitutionalViability`, `canonicalInstitutionalState`,
`witness_1864`, composed in Stage 2024), the compiled
Stage 1992 institutional power capstone, and Stage 1817
recognition. No prior distribution, determinant-profile or
option-set type exists in 1813-2016 drafts checked, so
`OptionDeterminants`/`ActorPowerProfile` are new and named
here. Name collision disclosed: Stage 1968
`PowerArchitecture.Dominates` is over 16-domain profiles;
this stage's `DeterminantDominates` is over the six
option determinants and is not identified with it.

Cross-wave joins (rewire 7.7, done): Stage 2008
`PowerConversionCapstone2008` and Stage 2016
`PowerNetworkCapstone2016` are imported here and both
headlines composed below and at Stage 2024; no interface
proposition stands in for either. Wave VIII is thereby
joined to Waves IV, V, VI and VII on one path.

**Status: PARTIAL (conditional).** Distribution arithmetic
proved in-model over supplied determinant indices; how the
indices are measured, derived from the economy, or
aggregated across the 16 domains is OPEN. No total-power
scalar is defined (plan Part III.5). Counts 0
closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerConversion PowerNetwork
  PowerArchitecture

/-- Kinds of actor across which power is distributed
(plan Wave VIII, Stage 2017). -/
inductive ActorKind where
  | individual
  | firm
  | institution
  | population
  deriving DecidableEq, Repr

/-- The six option determinants of plan Wave VIII:
W resources/wealth, R rights, C capabilities, A
institutional access, H health/material conditions,
T time/risk-bearing capacity. Indices supplied, not
derived; no component is a total-power score. -/
structure OptionDeterminants where
  wealth : Nat
  rights : Nat
  capability : Nat
  access : Nat
  health : Nat
  time : Nat
  deriving DecidableEq, Repr

/-- One actor's power profile: shared `Actor`, kind, and
the six determinants. Data only; no field states any
distribution conclusion. -/
structure ActorPowerProfile where
  actor : Actor
  kind : ActorKind
  determinants : OptionDeterminants
  deriving DecidableEq, Repr

/-- Componentwise dominance of determinant profiles: the
partial order of plan Part III.5, not a scalar. -/
def DeterminantDominates (a b : OptionDeterminants) : Prop :=
  b.wealth ≤ a.wealth ∧ b.rights ≤ a.rights ∧
    b.capability ≤ a.capability ∧ b.access ≤ a.access ∧
    b.health ≤ a.health ∧ b.time ≤ a.time

instance (a b : OptionDeterminants) :
    Decidable (DeterminantDominates a b) :=
  inferInstanceAs (Decidable
    (b.wealth ≤ a.wealth ∧ b.rights ≤ a.rights ∧
      b.capability ≤ a.capability ∧ b.access ≤ a.access ∧
      b.health ≤ a.health ∧ b.time ≤ a.time))

/-- Wealth component of a profile, for aggregate sums. -/
def profileWealth (p : ActorPowerProfile) : Nat :=
  p.determinants.wealth

/-- Aggregate wealth of a distribution. Aggregation is
lossy by design; Stage 2023 exhibits the loss. -/
def totalWealth (ps : List ActorPowerProfile) : Nat :=
  (ps.map profileWealth).sum

/-- Canonical farmer profile: reserves and time from the
Stage 1996 reserve household, other determinants at the
canonical threshold 10. -/
def farmerProfile : ActorPowerProfile :=
  ⟨farmer, ActorKind.individual, ⟨30, 10, 10, 10, 10, 30⟩⟩

/-- Pressed household profile: same rights, capability,
access and health as the farmer; wealth and time at the
Stage 1996 pressed household's level. -/
def pressedProfile : ActorPowerProfile :=
  ⟨⟨2⟩, ActorKind.individual, ⟨5, 10, 10, 10, 10, 5⟩⟩

/-- Firm profile: high wealth, canonical other legs. -/
def firmProfile : ActorPowerProfile :=
  ⟨⟨3⟩, ActorKind.firm, ⟨80, 10, 10, 10, 10, 30⟩⟩

/-- Institution profile: lower wealth than the firm,
higher rights and access -- incomparable with it. -/
def institutionProfile : ActorPowerProfile :=
  ⟨⟨4⟩, ActorKind.institution, ⟨50, 20, 10, 20, 10, 30⟩⟩

/-- The canonical Stage 2017 distribution. -/
def distribution2017 : List ActorPowerProfile :=
  [farmerProfile, pressedProfile, firmProfile,
    institutionProfile]

/-- Exact headline statement of the Stage 2008 power
conversion capstone, composed here and at Stage 2024
(rewire 7.7). Abbrev for that statement only; proof is the
real Stage 2008 theorem, checked exact. -/
abbrev PowerConversionCapstone2008Headline : Prop :=
  Converts materialFinancialChannel ∧
    channelGain wealthRuleChannel = 0 ∧
    financingThrough materialFinancialChannel 5 = 5 ∧
    financingThrough wealthRuleChannel 5 = 0 ∧
    institutionalGain 10
        (L8Intervention.conversionCap 2) = 2 ∧
    oversightCapacity canonicalGovernance >
      intervenedWeight bankResources 10
        (L8Intervention.conversionCap 2) ∧
    accessUnits true employerClassify farmerData = 1 ∧
    accessUnits true bankClassify farmerData = 0 ∧
    VerificationRecognised ∧
    accessUnderRule ruleV1 = 1 ∧
    accessUnderRule ruleV2 = 0 ∧
    (PowerConversion.Phi PowerConversion.bankProfile 2 1 3 4).productive = 7 ∧
    (PowerConversion.Phi PowerConversion.bankProfile 2 1 3 4).financial = 6 ∧
    ¬ PowerConversion.ProfileDominates PowerConversion.bankProfile PowerConversion.registryProfile ∧
    ¬ PowerConversion.ProfileDominates PowerConversion.registryProfile PowerConversion.bankProfile ∧
    PowerConversion.SocialTemporalCapstone2000Headline

/-- Exact headline statement of the Stage 2016 power
network capstone, composed here and at Stage 2024
(rewire 7.7). Abbrev for that statement only; proof is the
real Stage 2016 theorem, checked exact. -/
abbrev PowerNetworkCapstone2016Headline : Prop :=
  countSource verifierObj canonicalTypedEdges = 4 ∧
    MoreDependent farmerOnBank bankOnFarmer ∧
    centrality bankObj < centrality verifierObj ∧
    hasAuthoriseEdge verifierObj canonicalTypedEdges =
      false ∧
    MinimalCutSet canonicalNetwork [7] 0 8 ∧
    ¬ IsCutSet canonicalNetwork [3] 0 8 ∧
    domainShare PowerDomain.financial bank
        canonicalHoldings = 3 / 5 ∧
    ¬ SharesDominate bankShares ruleAuthorityShares ∧
    ¬ SharesDominate ruleAuthorityShares bankShares ∧
    CaptureWithRent canonicalFinancingGateEconomics
        capturedConfig ∧
    PowerNetwork.PowerConversionCapstone2008Headline

/-- Composition (Test C): the Stage 2008 headline theorem
itself, not a restated interface. -/
theorem power_conversion_capstone2008_composed :
    PowerConversionCapstone2008Headline :=
  powerConversionCapstone2008_PARTIAL

/-- Composition (Test C): the Stage 2016 headline theorem
itself, not a restated interface. -/
theorem power_network_capstone2016_composed :
    PowerNetworkCapstone2016Headline :=
  powerNetworkCapstone2016_PARTIAL

/-- Bridge witness (Test A): conversion and network
capstones applied -- channel converts, verifier edges
counted, capture with rent -- beside farmer dominance. -/
theorem conversion_network_bridge_witness :
    Converts materialFinancialChannel ∧
      countSource verifierObj canonicalTypedEdges = 4 ∧
      CaptureWithRent canonicalFinancingGateEconomics
          capturedConfig ∧
      DeterminantDominates farmerProfile.determinants
        pressedProfile.determinants :=
  ⟨power_conversion_capstone2008_composed.1,
    power_network_capstone2016_composed.1,
    power_network_capstone2016_composed.2.2.2.2.2.2.2.2.2.1,
    by decide⟩

/-- Bridge NEGATIVE (Test B, dropped hypotheses named:
channel unblocked leg, access determinant). Same model:
blocked channel gains nothing; farmer without access does
not dominate despite higher wealth. -/
theorem conversion_network_bridge_NEGATIVE :
    channelGain wealthRuleChannel = 0 ∧
      ¬ DeterminantDominates ⟨30, 10, 10, 0, 10, 30⟩
          pressedProfile.determinants ∧
      ¬ CoalitionCovers canonicalMatrix [bank] :=
  ⟨power_conversion_capstone2008_composed.2.1,
    by decide,
    coordination_leg_drop_NEGATIVE.1⟩

/-- Bridge hollow audit (Test D): gain flips with the
unblocked leg, dominance flips with access alone, capture
flips with governance configuration. -/
theorem conversion_network_bridge_hollow :
    channelGain materialFinancialChannel = 4 ∧
      channelGain { materialFinancialChannel with
          unblocked := false } = 0 ∧
      DeterminantDominates ⟨30, 10, 10, 10, 10, 30⟩
        pressedProfile.determinants ∧
      ¬ CaptureWithRent canonicalFinancingGateEconomics
          contestableConfig :=
  ⟨conversion_capstone_not_supplied_hollow.1,
    conversion_capstone_not_supplied_hollow.2.1,
    by decide,
    power_network_capstone_not_supplied_hollow.2.2.2.2.2.2⟩

/-- Dominance is reflexive, generally. -/
theorem determinantDominates_refl (a : OptionDeterminants) :
    DeterminantDominates a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- Dominance is transitive, generally: the partial order
composes, unlike influence itself (plan Wave I). -/
theorem determinantDominates_trans
    {a b c : OptionDeterminants}
    (hab : DeterminantDominates a b)
    (hbc : DeterminantDominates b c) :
    DeterminantDominates a c :=
  ⟨Nat.le_trans hbc.1 hab.1, Nat.le_trans hbc.2.1 hab.2.1,
    Nat.le_trans hbc.2.2.1 hab.2.2.1,
    Nat.le_trans hbc.2.2.2.1 hab.2.2.2.1,
    Nat.le_trans hbc.2.2.2.2.1 hab.2.2.2.2.1,
    Nat.le_trans hbc.2.2.2.2.2 hab.2.2.2.2.2⟩

/-- Headline (PARTIAL as a stage, proved in-model): the
distribution spans individual, firm and institution; the
farmer determinant-dominates the pressed household; firm
and institution are incomparable in both directions, so
no total order and no total-power scalar ranks them;
aggregate wealth is 165. -/
theorem powerDistributionAcrossActors2017_canonical_check_PARTIAL :
    farmerProfile.kind = ActorKind.individual ∧
      firmProfile.kind = ActorKind.firm ∧
      institutionProfile.kind = ActorKind.institution ∧
      DeterminantDominates farmerProfile.determinants
        pressedProfile.determinants ∧
      ¬ DeterminantDominates firmProfile.determinants
          institutionProfile.determinants ∧
      ¬ DeterminantDominates institutionProfile.determinants
          firmProfile.determinants ∧
      totalWealth distribution2017 = 165 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide,
    by decide⟩

/-- Witness (Test A): headline applied on the canonical
path -- farmer recognised (1817), reserve household waits
three periods (1996), institutional state viable (1864),
institutional power capstone leg (1992), and the farmer
dominates the pressed profile in the distribution. -/
theorem witness_2017 :
    farmerProfile.actor = farmer ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      CanWait reserveHousehold 3 ∧
      InstitutionalViability canonicalInstitutionalState ∧
      (PowerConversionCapstone2008Headline ∧
        PowerNetworkCapstone2016Headline) ∧
      DeterminantDominates farmerProfile.determinants
        pressedProfile.determinants :=
  ⟨rfl, witness_1817.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.1,
    witness_1864.1,
    ⟨power_conversion_capstone2008_composed,
      power_network_capstone2016_composed⟩,
    powerDistributionAcrossActors2017_canonical_check_PARTIAL.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis named: access).
Drop the farmer's access to 0, keeping wealth, rights,
capability, health and time, and dominance over the
pressed profile fails although wealth is strictly
higher: wealth alone is not dominance. Aggregate leg:
two distributions with equal total wealth, one
concentrated, are different distributions -- the
aggregate does not determine the distribution
(translation loss, ROIE Section 6). -/
theorem distribution_leg_drop_NEGATIVE :
    ¬ DeterminantDominates ⟨30, 10, 10, 0, 10, 30⟩
        pressedProfile.determinants ∧
      pressedProfile.determinants.wealth <
        (⟨30, 10, 10, 0, 10, 30⟩ : OptionDeterminants).wealth ∧
      totalWealth
          [⟨farmer, ActorKind.individual,
              ⟨60, 10, 10, 10, 10, 30⟩⟩,
            ⟨⟨2⟩, ActorKind.individual,
              ⟨40, 10, 10, 10, 10, 30⟩⟩] =
        totalWealth
          [⟨farmer, ActorKind.individual,
              ⟨100, 10, 10, 10, 10, 30⟩⟩,
            ⟨⟨2⟩, ActorKind.individual,
              ⟨0, 10, 10, 10, 10, 30⟩⟩] ∧
      (⟨60, 10, 10, 10, 10, 30⟩ : OptionDeterminants) ≠
        ⟨100, 10, 10, 10, 10, 30⟩ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Hollow audit (Test D): dominance is not a supplied
field. Same wealth, rights, capability, health and time;
access alone flips dominance over the pressed profile. -/
theorem distribution_not_supplied_hollow :
    DeterminantDominates ⟨30, 10, 10, 10, 10, 30⟩
        pressedProfile.determinants ∧
      ¬ DeterminantDominates ⟨30, 10, 10, 0, 10, 30⟩
          pressedProfile.determinants := by
  refine ⟨by decide, by decide⟩

end PowerDistribution

#print axioms PowerDistribution.determinantDominates_trans
#print axioms PowerDistribution.power_conversion_capstone2008_composed
#print axioms PowerDistribution.power_network_capstone2016_composed
#print axioms PowerDistribution.conversion_network_bridge_witness
#print axioms PowerDistribution.conversion_network_bridge_NEGATIVE
#print axioms PowerDistribution.conversion_network_bridge_hollow
#print axioms PowerDistribution.powerDistributionAcrossActors2017_canonical_check_PARTIAL
#print axioms PowerDistribution.witness_2017
#print axioms PowerDistribution.distribution_leg_drop_NEGATIVE
#print axioms PowerDistribution.distribution_not_supplied_hollow
