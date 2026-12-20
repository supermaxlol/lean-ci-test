/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OptionExpansionAndForeclosure2021
import SocialReproductionMechanisms1997
import SocialTemporalPowerCapstone2000

/-!
# Intergenerational power transmission (Stage 2022, Wave VIII)

Plan: represent transmission through wealth, institutions,
education and access. A child's determinants are derived
from the parent's by named channels -- wealth transfer,
education, inherited access, health support, time support
-- each channel load-bearing, none supplied as the child's
Omega. Advantage persists under equal transmission
parameters, and equalising parameters can break the
persistence: transmission is a mechanism, not destiny.
Composition: Stages 2017 dominance, 2020 Omega, 2021
foreclosure channels. Cross-wave join (rewire 7.7, done):
Stage 1997 `SocialReproductionMechanisms1997` and the
Stage 2000 social/temporal capstone are imported here and
both headlines composed in the witness below; no interface
proposition stands in for either, and no other statement
changed. The 1997 access/barrier mechanism and the 2022
channel mechanism are composed, not identified: different
state coordinates, same persistence question.

**Status: PARTIAL (conditional).** Transmission channels
are stipulated arithmetic; empirical transmission rates,
household formation and the Wave V population pathways
are OPEN, link by link, with no direct inequality-to-
biology claim (plan Wave V). Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- Transmission channels from parent to child: wealth
transfer, education (capability), inherited institutional
access, health support, time support. -/
structure TransmissionParams where
  wealthTransfer : Nat
  education : Nat
  accessInheritance : Nat
  healthSupport : Nat
  timeSupport : Nat
  deriving DecidableEq, Repr

/-- Child determinants derived from parent determinants
and the channels: half the parent's wealth, capability
and time carry over, plus the named transfers; rights
carry over; access and health come through the channels. -/
def childDeterminants (parent : OptionDeterminants)
    (p : TransmissionParams) : OptionDeterminants :=
  ⟨parent.wealth / 2 + p.wealthTransfer, parent.rights,
    parent.capability / 2 + p.education,
    p.accessInheritance, p.healthSupport,
    parent.time / 2 + p.timeSupport⟩

/-- Canonical transmission parameters. -/
def canonicalTransmission : TransmissionParams :=
  ⟨10, 5, 10, 10, 10⟩

/-- No transmission through any channel. -/
def zeroTransmission : TransmissionParams :=
  ⟨0, 0, 0, 0, 0⟩

/-- Exact headline statement of Stage 1997 social
reproduction mechanisms, composed in the witness below
(rewire 7.7). Abbrev for that statement only; proof is the
real Stage 1997 theorem, checked exact. -/
abbrev SocialReproduction1997Headline : Prop :=
  advantagedLineage.opportunity =
      disadvantagedLineage.opportunity ∧
    advantagedLineage.reserves = reserveHousehold.reserves ∧
    disadvantagedLineage.reserves =
      pressedHousehold.reserves ∧
    (NextGeneration advantagedLineage).opportunity = 14 ∧
    (NextGeneration disadvantagedLineage).opportunity = 7 ∧
    (NextGeneration disadvantagedLineage).opportunity <
      (NextGeneration advantagedLineage).opportunity

/-- Exact headline statement of the Stage 2000
social/temporal capstone, composed in the witness below
(rewire 7.7). Abbrev for that statement only; proof is the
real Stage 2000 theorem, checked exact. -/
abbrev SocialTemporalCapstone2000Headline : Prop :=
  AgendaPower canonicalAgenda ∧
    ¬ Attended canonicalAgenda Issue.herdHealth ∧
    NormAccepted canonicalNorms
      Conduct.cooperativeOwnership ∧
    NormSanctioned canonicalNorms Conduct.distressSale ∧
    CapabilityIndex canonicalConditions = 6 ∧
    CanWait reserveHousehold 3 ∧
    MustSellNow pressedHousehold ∧
    reserveHousehold.price = pressedHousehold.price ∧
    (NextGeneration advantagedLineage).opportunity = 14 ∧
    (NextGeneration disadvantagedLineage).opportunity = 7 ∧
    Counterpower canonicalCoalition ∧
    VoluntaryChoice canonicalPreferences fullFeasible
      ChoiceOption.keepHerd ∧
    ImposedChoice [ChoiceOption.sellHerd]
      ChoiceOption.sellHerd ∧
    SocialTemporalPower.InstitutionalCapstone1992Headline

/-- Composition (Test C): the Stage 1997 headline theorem
itself, not a restated interface. -/
theorem social_reproduction1997_composed :
    SocialReproduction1997Headline :=
  socialReproductionMechanisms1997_canonical_check_PARTIAL

/-- Composition (Test C): the Stage 2000 headline theorem
itself, not a restated interface. -/
theorem social_temporal_capstone2000_composed :
    SocialTemporalCapstone2000Headline :=
  socialTemporalPowerCapstone2000_PARTIAL

/-- Bridge witness (Test A): 1997 divergence and 2000
agenda/counterpower legs applied beside child Omega
persistence at equal transmission parameters. -/
theorem reproduction_bridge_witness :
    (NextGeneration advantagedLineage).opportunity = 14 ∧
      (NextGeneration disadvantagedLineage).opportunity = 7 ∧
      AgendaPower canonicalAgenda ∧
      FutureOption.invest ∈
        Omega (childDeterminants farmerProfile.determinants
          canonicalTransmission) :=
  ⟨social_reproduction1997_composed.2.2.2.1,
    social_reproduction1997_composed.2.2.2.2.1,
    social_temporal_capstone2000_composed.1,
    by decide⟩

/-- Bridge NEGATIVE (Test B, dropped hypotheses named:
institutional access/barrier difference, transmission
channels). Same model: equal access and barrier give equal
next opportunity; zero transmission forecloses invest in
one generation. -/
theorem reproduction_bridge_NEGATIVE :
    (NextGeneration ⟨10, 30, 3, 3⟩).opportunity =
        (NextGeneration ⟨10, 5, 3, 3⟩).opportunity ∧
      FutureOption.invest ∉
        Omega (childDeterminants farmerProfile.determinants
          zeroTransmission) ∧
      ¬ Counterpower aloneCoalition :=
  ⟨reproduction_leg_drop_NEGATIVE.1,
    by decide,
    counterpower_leg_drop_NEGATIVE.1⟩

/-- Bridge hollow audit (Test D): next opportunity flips
with access/barrier alone and child invest flips with
transmission parameters alone; neither outcome is a
supplied field of the parent state. -/
theorem reproduction_bridge_hollow :
    (NextGeneration ⟨10, 30, 6, 2⟩).opportunity ≠
        (NextGeneration ⟨10, 30, 1, 4⟩).opportunity ∧
      FutureOption.invest ∈
        Omega (childDeterminants farmerProfile.determinants
          canonicalTransmission) ∧
      FutureOption.invest ∉
        Omega (childDeterminants farmerProfile.determinants
          zeroTransmission) :=
  ⟨reproduction_not_supplied_hollow.2.2,
    by decide, by decide⟩

/-- Transmission is monotone in the parent, generally: a
dominating parent's child determinant-dominates the
dominated parent's child at equal parameters, so Omega
inclusion follows by Stage 2020. -/
theorem childDeterminants_mono
    {a b : OptionDeterminants} (p : TransmissionParams)
    (h : DeterminantDominates a b) :
    DeterminantDominates (childDeterminants a p)
      (childDeterminants b p) := by
  obtain ⟨hW, hR, hC, _hA, _hH, hT⟩ := h
  refine ⟨by simp [childDeterminants]; omega, hR,
    by simp [childDeterminants]; omega,
    Nat.le_refl _, Nat.le_refl _,
    by simp [childDeterminants]; omega⟩

/-- Headline (PARTIAL as a stage, proved in-model): at
equal canonical transmission, the farmer's child keeps
all six options and the pressed household's child loses
invest -- advantage persists through the channels; with
equalising wealth transfer the pressed child regains
invest, so persistence is conditional, not destiny. -/
theorem intergenerationalPowerTransmission2022_canonical_check_PARTIAL :
    Omega (childDeterminants farmerProfile.determinants
        canonicalTransmission) = allOptions ∧
      FutureOption.invest ∉
        Omega (childDeterminants pressedProfile.determinants
          canonicalTransmission) ∧
      FutureOption.wait ∈
        Omega (childDeterminants pressedProfile.determinants
          canonicalTransmission) ∧
      FutureOption.invest ∈
        Omega (childDeterminants pressedProfile.determinants
          ⟨20, 5, 10, 10, 10⟩) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Witness (Test A): transmission on the canonical path
with the Stage 1997 reproduction and Stage 2000 capstone
headlines composed -- divergence 14 against 7 in 1997, and
children's Omegas differ on invest at equal parameters. -/
theorem witness_2022 :
    (SocialReproduction1997Headline ∧
      SocialTemporalCapstone2000Headline) ∧
      FutureOption.invest ∈
        Omega (childDeterminants farmerProfile.determinants
          canonicalTransmission) ∧
      FutureOption.invest ∉
        Omega (childDeterminants pressedProfile.determinants
          canonicalTransmission) :=
  ⟨⟨social_reproduction1997_composed,
      social_temporal_capstone2000_composed⟩,
    by decide, by decide⟩

/-- NEGATIVE (Test B, dropped hypotheses named: the
transmission channels). Drop every channel and the
farmer's child keeps only wait and sellNow -- invest,
borrow, train and appeal are foreclosed in one generation
although the parent held all six. -/
theorem transmission_leg_drop_NEGATIVE :
    Omega farmerProfile.determinants = allOptions ∧
      Omega (childDeterminants farmerProfile.determinants
          zeroTransmission) =
        [FutureOption.wait, FutureOption.sellNow] ∧
      FutureOption.invest ∉
        Omega (childDeterminants farmerProfile.determinants
          zeroTransmission) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Hollow audit (Test D): the child's Omega is not a
supplied field. Same parent; transmission parameters
alone flip invest for the child. -/
theorem transmission_not_supplied_hollow :
    FutureOption.invest ∈
        Omega (childDeterminants farmerProfile.determinants
          canonicalTransmission) ∧
      FutureOption.invest ∉
        Omega (childDeterminants farmerProfile.determinants
          zeroTransmission) := by
  refine ⟨by decide, by decide⟩

end PowerDistribution

/-- General headline (Stage 2022, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `intergenerationalPowerTransmission2022_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem intergenerationalPowerTransmission2022_PARTIAL
    {a b : OptionDeterminants} (p : TransmissionParams)
    (h : DeterminantDominates a b) (o : FutureOption)
    (ho : o ∈ Omega (childDeterminants b p)) :
    o ∈ Omega (childDeterminants a p) :=
  omega_mono (childDeterminants_mono p h) o ho

#print axioms PowerDistribution.childDeterminants_mono
#print axioms PowerDistribution.social_reproduction1997_composed
#print axioms PowerDistribution.social_temporal_capstone2000_composed
#print axioms PowerDistribution.reproduction_bridge_witness
#print axioms PowerDistribution.reproduction_bridge_NEGATIVE
#print axioms PowerDistribution.reproduction_bridge_hollow
#print axioms PowerDistribution.intergenerationalPowerTransmission2022_canonical_check_PARTIAL
#print axioms PowerDistribution.intergenerationalPowerTransmission2022_PARTIAL
#print axioms PowerDistribution.witness_2022
#print axioms PowerDistribution.transmission_leg_drop_NEGATIVE
#print axioms PowerDistribution.transmission_not_supplied_hollow
