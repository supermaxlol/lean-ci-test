/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PopulationCohortPowerOutcomes2023

/-!
# Power distribution and viability capstone (Stage 2024, Wave VIII)

Plan: connect power distribution, individual agency and
long-run viability. Core theorem target of Wave VIII: a
policy can preserve aggregate productive output while
reducing the feasible option sets of some populations, so
aggregate output or aggregate welfare proxies are
insufficient for assessing institutional viability; viability
must preserve relevant capabilities, not just the continued
operation of the dominant institution (OWRV link, Part V).
Part VII negatives composed here: aggregate output can be
preserved while certain populations lose future options,
and a stable institution can preserve its own survival
(Stages 1861-1864 `InstitutionalViability`) while the
population option viability defined here fails.

Composition (exact): Stage 2017 distribution and
dominance, 2018 within/between, 2019 capability versus
rights, 2020 Omega = f(W, R, C, A, H, T) and monotonicity,
2021 expansion/foreclosure, 2022 transmission, 2023
cohort vectors, Stage 1996 temporal bridge, Stages
1861-1864 institutional viability (`witness_1864`), and
the Stage 2008 conversion and Stage 2016 network capstone
headlines composed as final conjunct (rewire 7.7, done;
imported at Stage 2017).

**Status: PARTIAL (conditional).** The core theorem is
proved in-model over stipulated determinant indices and a
stipulated output proxy (wealth component); deriving
output from production, determinants from the economy,
and any normative viability threshold are OPEN. No
unconditional joint equilibrium and no legitimacy claim.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10
PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- Aggregate output proxy: sum of the wealth components.
Stipulated and disclosed; production derivation OPEN. -/
def aggregateOutput (ps : List ActorPowerProfile) : Nat :=
  totalWealth ps

/-- Population option viability: every member keeps the
core options invest and wait in Omega. A capability
floor, not an aggregate. -/
def PopulationViable (ps : List ActorPowerProfile) : Prop :=
  ∀ p ∈ ps, FutureOption.invest ∈ Omega p.determinants ∧
    FutureOption.wait ∈ Omega p.determinants

instance (ps : List ActorPowerProfile) :
    Decidable (PopulationViable ps) :=
  inferInstanceAs (Decidable
    (∀ p ∈ ps, FutureOption.invest ∈ Omega p.determinants ∧
      FutureOption.wait ∈ Omega p.determinants))

/-- Before the policy: two profiles, wealth 60 and 40,
both with all six options. Aggregate output 100. -/
def populationBefore : List ActorPowerProfile :=
  [wealthProfile farmer 60, wealthProfile ⟨2⟩ 40]

/-- After the policy: wealth 80 and 20, aggregate output
still 100; the second profile loses access and time, so
invest, borrow and wait are foreclosed for it. -/
def populationAfter : List ActorPowerProfile :=
  [wealthProfile farmer 80,
    ⟨⟨2⟩, ActorKind.individual, ⟨20, 10, 10, 0, 10, 5⟩⟩]

/-- Aggregate output is invariant under a pure wealth
transfer between two profiles, generally -- the
arithmetic inside the core theorem. -/
theorem aggregateOutput_transfer (a b : Actor)
    (x y n : Nat) (hn : n ≤ y) :
    aggregateOutput
        [wealthProfile a (x + n), wealthProfile b (y - n)] =
      aggregateOutput [wealthProfile a x, wealthProfile b y] := by
  simp [aggregateOutput, totalWealth, profileWealth,
    wealthProfile]
  omega

/-- Core theorem (PARTIAL as a stage, proved in-model):
aggregate output is preserved (100 = 100) while the
second population member's Omega strictly shrinks (invest
and wait present before, absent after), population option
viability holds before and fails after, and the Stage
1864 institutional state remains viable throughout --
institutional survival does not certify population
viability, and aggregate output does not certify either. -/
theorem powerDistributionViabilityCapstone2024_PARTIAL :
    aggregateOutput populationAfter =
        aggregateOutput populationBefore ∧
      aggregateOutput populationBefore = 100 ∧
      PopulationViable populationBefore ∧
      ¬ PopulationViable populationAfter ∧
      FutureOption.invest ∈
        Omega (wealthProfile ⟨2⟩ 40).determinants ∧
      FutureOption.invest ∉
        Omega (⟨20, 10, 10, 0, 10, 5⟩ : OptionDeterminants) ∧
      FutureOption.wait ∉
        Omega (⟨20, 10, 10, 0, 10, 5⟩ : OptionDeterminants) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      (PowerConversionCapstone2008Headline ∧
        PowerNetworkCapstone2016Headline) := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, witness_1864.1,
    ⟨power_conversion_capstone2008_composed,
      power_network_capstone2016_composed⟩⟩

/-- Witness (Test A): the wave on one path -- distribution
dominance (2017), within/between independence (2018),
exercise (2019), farmer Omega (2020), foreclosure (2021),
transmission persistence (2022), cohort aggregate loss
(2023), and the core aggregate-preserved shrink. -/
theorem witness_2024 :
    DeterminantDominates farmerProfile.determinants
        pressedProfile.determinants ∧
      groupWealth groupUnequal = groupWealth groupUniform ∧
      CanExercise farmerProfile 10 10 10 ∧
      Omega farmerProfile.determinants = allOptions ∧
      FutureOption.invest ∉
        Omega (forecloseAccess farmerProfile.determinants) ∧
      FutureOption.invest ∉
        Omega (childDeterminants pressedProfile.determinants
          canonicalTransmission) ∧
      cohortAggregate cohortA = cohortAggregate cohortB ∧
      aggregateOutput populationAfter =
        aggregateOutput populationBefore ∧
      ¬ PopulationViable populationAfter :=
  ⟨powerDistributionAcrossActors2017_canonical_check_PARTIAL.2.2.2.1,
    withinGroupAndBetweenGroupPower2018_canonical_check_PARTIAL.1,
    capabilityVsFormalRights2019_canonical_check_PARTIAL.1,
    individualFeasibleOptionSet2020_canonical_check_PARTIAL.1,
    optionExpansionAndForeclosure2021_canonical_check_PARTIAL.2.2.2.2.1,
    intergenerationalPowerTransmission2022_canonical_check_PARTIAL.2.1,
    populationCohortPowerOutcomes2023_canonical_check_PARTIAL.1,
    powerDistributionViabilityCapstone2024_PARTIAL.1,
    powerDistributionViabilityCapstone2024_PARTIAL.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis named: the
population viability floor). Drop the floor and assess by
aggregate output alone: output is preserved and the
institution is viable, yet a population member has lost
invest and wait. Aggregate assessment certifies what the
floor rejects -- the Wave VIII insufficiency result. -/
theorem capstone_leg_drop_NEGATIVE :
    aggregateOutput populationAfter =
        aggregateOutput populationBefore ∧
      InstitutionalViability canonicalInstitutionalState ∧
      ¬ PopulationViable populationAfter ∧
      PopulationViable populationBefore := by
  refine ⟨by decide, witness_1864.1, by decide, by decide⟩

/-- Hollow audit (Test D): population viability is not a
supplied field and not the aggregate. Same aggregate
output 100 before and after; member determinants alone
flip viability. -/
theorem capstone_not_supplied_hollow :
    aggregateOutput populationBefore = 100 ∧
      aggregateOutput populationAfter = 100 ∧
      PopulationViable populationBefore ∧
      ¬ PopulationViable populationAfter := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end PowerDistribution

#print axioms PowerDistribution.aggregateOutput_transfer
#print axioms PowerDistribution.powerDistributionViabilityCapstone2024_PARTIAL
#print axioms PowerDistribution.witness_2024
#print axioms PowerDistribution.capstone_leg_drop_NEGATIVE
#print axioms PowerDistribution.capstone_not_supplied_hollow
