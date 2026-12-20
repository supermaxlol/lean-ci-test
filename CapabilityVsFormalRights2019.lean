/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WithinGroupAndBetweenGroupPower2018

/-!
# Capability versus formal rights (Stage 2019, Wave VIII)

Plan: separate nominal rights from practical capacity to
exercise them. Part VII negative carried as headline leg:
a legal right does not automatically imply the practical
capacity to exercise it, and capability without the right
is not exercise either. Composition: Stage 2017
determinants (R rights, C capability, A access are
separate components, never collapsed), Stage 1996 temporal
bridge -- the pressed household holds the same price and
the formal option to sell, but cannot refuse terms.

**Status: PARTIAL (conditional).** Threshold arithmetic
proved in-model; where rights, capability and access
thresholds come from, and their measurement, are OPEN.
Normative legitimacy of any right is not established
(ROIE Section 3). Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- Holding a formal right at a stated entitlement
threshold: the R determinant alone. -/
def HasFormalRight (p : ActorPowerProfile)
    (threshold : Nat) : Prop :=
  threshold ≤ p.determinants.rights

instance (p : ActorPowerProfile) (threshold : Nat) :
    Decidable (HasFormalRight p threshold) :=
  inferInstanceAs (Decidable
    (threshold ≤ p.determinants.rights))

/-- Practical capacity to exercise: formal right and
capability and access, each leg named and separate. -/
def CanExercise (p : ActorPowerProfile)
    (rightThreshold capabilityThreshold
      accessThreshold : Nat) : Prop :=
  HasFormalRight p rightThreshold ∧
    capabilityThreshold ≤ p.determinants.capability ∧
    accessThreshold ≤ p.determinants.access

instance (p : ActorPowerProfile)
    (r c a : Nat) : Decidable (CanExercise p r c a) :=
  inferInstanceAs (Decidable
    (HasFormalRight p r ∧
      c ≤ p.determinants.capability ∧
      a ≤ p.determinants.access))

/-- Rights-rich, capability-poor profile. -/
def rightsRichProfile : ActorPowerProfile :=
  ⟨⟨6⟩, ActorKind.individual, ⟨30, 20, 0, 10, 10, 30⟩⟩

/-- Capability-rich, rights-poor profile. -/
def capabilityRichProfile : ActorPowerProfile :=
  ⟨⟨7⟩, ActorKind.individual, ⟨30, 0, 20, 10, 10, 30⟩⟩

/-- Exercise implies the formal right, generally -- and
only that leg is implied. -/
theorem canExercise_implies_right
    {p : ActorPowerProfile} {r c a : Nat}
    (h : CanExercise p r c a) : HasFormalRight p r :=
  h.1

/-- Exercise is monotone in the profile, generally: a
dominating profile exercises every right the dominated
profile can, at the same thresholds (Stage 2017 order). -/
theorem canExercise_mono {p q : ActorPowerProfile}
    {r c a : Nat}
    (hdom : DeterminantDominates p.determinants
      q.determinants)
    (h : CanExercise q r c a) : CanExercise p r c a :=
  ⟨Nat.le_trans h.1 hdom.2.1,
    Nat.le_trans h.2.1 hdom.2.2.1,
    Nat.le_trans h.2.2 hdom.2.2.2.1⟩

/-- Headline (PARTIAL as a stage, proved in-model): the
farmer can exercise at canonical thresholds; the
rights-rich profile holds the right at threshold 20 but
cannot exercise it; the capability-rich profile meets the
capability leg but holds no right and cannot exercise.
Rights, capability and access do not collapse. -/
theorem capabilityVsFormalRights2019_canonical_check_PARTIAL :
    CanExercise farmerProfile 10 10 10 ∧
      HasFormalRight rightsRichProfile 20 ∧
      ¬ CanExercise rightsRichProfile 10 10 10 ∧
      10 ≤ capabilityRichProfile.determinants.capability ∧
      ¬ HasFormalRight capabilityRichProfile 10 ∧
      ¬ CanExercise capabilityRichProfile 10 10 10 := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Witness (Test A): farmer exercises on the canonical
path, recognised (1817); temporal bridge (1996): same
price, reserve household can refuse terms, pressed
household cannot -- formal option to sell without the
practical capacity to refuse. -/
theorem witness_2019 :
    CanExercise farmerProfile 10 10 10 ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      reserveHousehold.price = pressedHousehold.price ∧
      TemporalOption.refuseTerms ∈
        FeasibleOptions reserveHousehold ∧
      TemporalOption.refuseTerms ∉
        FeasibleOptions pressedHousehold :=
  ⟨capabilityVsFormalRights2019_canonical_check_PARTIAL.1, witness_1817.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.2.2.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named per leg):
drop capability and the right is unexercisable; drop the
right and capability is unexercisable; drop access and
the farmer's exercise fails at access threshold 11
although right and capability legs hold. -/
theorem capability_leg_drop_NEGATIVE :
    HasFormalRight rightsRichProfile 10 ∧
      ¬ CanExercise rightsRichProfile 10 10 10 ∧
      ¬ HasFormalRight capabilityRichProfile 10 ∧
      ¬ CanExercise capabilityRichProfile 10 10 10 ∧
      HasFormalRight farmerProfile 10 ∧
      ¬ CanExercise farmerProfile 10 10 11 := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Hollow audit (Test D): exercisability is not a
supplied field. Same actor kind, wealth, rights, access,
health and time; capability alone flips exercise. -/
theorem capability_not_supplied_hollow :
    CanExercise
        ⟨farmer, ActorKind.individual,
          ⟨30, 10, 10, 10, 10, 30⟩⟩ 10 10 10 ∧
      ¬ CanExercise
          ⟨farmer, ActorKind.individual,
            ⟨30, 10, 0, 10, 10, 30⟩⟩ 10 10 10 := by
  refine ⟨by decide, by decide⟩

end PowerDistribution

/-- General headline (Stage 2019, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `capabilityVsFormalRights2019_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem capabilityVsFormalRights2019_PARTIAL {p q : ActorPowerProfile}
    {r c a : Nat}
    (hdom : DeterminantDominates p.determinants q.determinants)
    (h : CanExercise q r c a) :
    CanExercise p r c a :=
  canExercise_mono hdom h

#print axioms PowerDistribution.canExercise_mono
#print axioms PowerDistribution.capabilityVsFormalRights2019_canonical_check_PARTIAL
#print axioms PowerDistribution.capabilityVsFormalRights2019_PARTIAL
#print axioms PowerDistribution.witness_2019
#print axioms PowerDistribution.capability_leg_drop_NEGATIVE
#print axioms PowerDistribution.capability_not_supplied_hollow
