/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import TemporalOptionSettingPower1996

/-!
# Social reproduction mechanisms (Stage 1997, Wave V)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave V): how
institutions transmit opportunities and disadvantages across
generations. Two lineages start with identical opportunity;
the one whose reserves let it wait (Stage 1996) also faces
institutional access exceeding its barrier, the pressed
lineage faces barrier exceeding access, and one generation
later their opportunities have diverged -- transmission is
the access/barrier mechanism, not a supplied inheritance
outcome. Where access does not exceed barrier, opportunity
does not grow: disadvantage reproduces itself in-model.

Overlap audit (exact): reuses Stage 1996
`reserveHousehold`/`pressedHousehold` reserves as the two
lineages' starting reserves, Stages 1993-1995 path. No
prior generation, inheritance or transmission type exists
in 1813-1996 (Stage 1853-1860 feedback is classification
feedback on gates, bridged by subject only), so
`GenerationState`/`NextGeneration` are new and named here
(plan Part V). Part VII negatives: equal starting
opportunity does not imply equal next-generation
opportunity; aggregate stability can hide lineage decline.

**Status: PARTIAL (conditional).** One-step transmission
arithmetic proved in-model over supplied access and barrier;
real inheritance channels (wealth, education, networks) and
their magnitudes are OPEN and empirical. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace SocialTemporalPower

open InstitutionalAccessControl EpistemicPower InstitutionalPower

/-- One generation's position: opportunity, reserves,
institutional access and barrier faced. -/
structure GenerationState where
  opportunity : Nat
  reserves : Nat
  access : Nat
  barrier : Nat
  deriving DecidableEq, Repr

/-- Transmission step: next opportunity and reserves move by
access net of barrier; access and barrier persist unless
institutions change them (that change is not modelled). -/
def NextGeneration (s : GenerationState) : GenerationState :=
  ⟨s.opportunity + s.access - s.barrier,
    s.reserves + s.access - s.barrier, s.access, s.barrier⟩

/-- Advantaged lineage: reserve household's reserves, access
exceeding barrier. -/
def advantagedLineage : GenerationState := ⟨10, 30, 6, 2⟩

/-- Disadvantaged lineage: same starting opportunity, pressed
household's reserves, barrier exceeding access. -/
def disadvantagedLineage : GenerationState := ⟨10, 5, 1, 4⟩

/-- Persistence, generally: where access does not exceed
barrier, next-generation opportunity does not grow --
disadvantage reproduces without any new exclusion event. -/
theorem reproduction_persistence {s : GenerationState}
    (h : s.access ≤ s.barrier) :
    (NextGeneration s).opportunity ≤ s.opportunity := by
  simp only [NextGeneration]
  omega

/-- Transmission is monotone in access, generally: more
institutional access never lowers next opportunity. -/
theorem next_opportunity_mono_access (o r a a' b : Nat)
    (h : a ≤ a') :
    (NextGeneration ⟨o, r, a, b⟩).opportunity ≤
      (NextGeneration ⟨o, r, a', b⟩).opportunity := by
  simp only [NextGeneration]
  omega

/-- Headline (PARTIAL as a stage, proved in-model): equal
starting opportunity 10 and reserves inherited from the
Stage 1996 households; one generation later opportunity is
14 against 7 -- divergence produced by the access/barrier
mechanism alone. -/
theorem socialReproductionMechanisms1997_canonical_check_PARTIAL :
    advantagedLineage.opportunity =
        disadvantagedLineage.opportunity ∧
      advantagedLineage.reserves = reserveHousehold.reserves ∧
      disadvantagedLineage.reserves =
        pressedHousehold.reserves ∧
      (NextGeneration advantagedLineage).opportunity = 14 ∧
      (NextGeneration disadvantagedLineage).opportunity = 7 ∧
      (NextGeneration disadvantagedLineage).opportunity <
        (NextGeneration advantagedLineage).opportunity :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- Witness (Test A): headline applied with temporal legs
explicit -- the lineage that could wait (1996) gains
opportunity, the lineage forced to sell loses it. -/
theorem witness_1997 :
    CanWait reserveHousehold 3 ∧
      MustSellNow pressedHousehold ∧
      (NextGeneration advantagedLineage).opportunity = 14 ∧
      (NextGeneration disadvantagedLineage).opportunity = 7 ∧
      CapabilityIndex canonicalConditions = 6 :=
  ⟨temporalOptionSettingPower1996_canonical_check_PARTIAL.2.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.2.1,
    socialReproductionMechanisms1997_canonical_check_PARTIAL.2.2.2.1,
    socialReproductionMechanisms1997_canonical_check_PARTIAL.2.2.2.2.1,
    biopoliticalPopulationPower1995_canonical_check_PARTIAL.1⟩

/-- NEGATIVE (Test B, dropped hypothesis named): drop the
institutional difference -- equal access and barrier on
equal starting opportunity give equal next opportunity;
and barrier-dominant access never grows opportunity.
Divergence needs the mechanism, it is not supplied. -/
theorem reproduction_leg_drop_NEGATIVE :
    (NextGeneration ⟨10, 30, 3, 3⟩).opportunity =
        (NextGeneration ⟨10, 5, 3, 3⟩).opportunity ∧
      (NextGeneration disadvantagedLineage).opportunity ≤
        disadvantagedLineage.opportunity ∧
      ¬ (10 < (NextGeneration disadvantagedLineage).opportunity) :=
  ⟨by decide,
    reproduction_persistence (by decide), by decide⟩

/-- Hollow audit (Test D): next opportunity is not a field
of the lineage. Same starting opportunity and reserves;
access/barrier alone flip the next generation between
growth and decline. -/
theorem reproduction_not_supplied_hollow :
    (NextGeneration ⟨10, 30, 6, 2⟩).opportunity = 14 ∧
      (NextGeneration ⟨10, 30, 1, 4⟩).opportunity = 7 ∧
      (NextGeneration ⟨10, 30, 6, 2⟩).opportunity ≠
        (NextGeneration ⟨10, 30, 1, 4⟩).opportunity :=
  ⟨by decide, by decide, by decide⟩

end SocialTemporalPower

/-- General headline (Stage 1997, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `socialReproductionMechanisms1997_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem socialReproductionMechanisms1997_PARTIAL :
    (∀ {s : GenerationState}, s.access ≤ s.barrier →
      (NextGeneration s).opportunity ≤ s.opportunity) ∧
    (∀ (o r a a' b : Nat), a ≤ a' →
      (NextGeneration ⟨o, r, a, b⟩).opportunity ≤
        (NextGeneration ⟨o, r, a', b⟩).opportunity) :=
  ⟨fun h => reproduction_persistence h,
   fun o r a a' b h => next_opportunity_mono_access o r a a' b h⟩

#print axioms SocialTemporalPower.reproduction_persistence
#print axioms SocialTemporalPower.next_opportunity_mono_access
#print axioms SocialTemporalPower.socialReproductionMechanisms1997_canonical_check_PARTIAL
#print axioms SocialTemporalPower.socialReproductionMechanisms1997_PARTIAL
#print axioms SocialTemporalPower.witness_1997
#print axioms SocialTemporalPower.reproduction_leg_drop_NEGATIVE
#print axioms SocialTemporalPower.reproduction_not_supplied_hollow
