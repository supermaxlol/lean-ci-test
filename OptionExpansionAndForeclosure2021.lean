/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IndividualFeasibleOptionSet2020

/-!
# Option expansion and foreclosure (Stage 2021, Wave VIII)

Plan: model how institutional decisions expand or remove
possibilities. A decision here is a named transformation
of the determinant profile (grant access, withdraw
access); its effect on Omega is derived by Stage 2020
monotonicity, never asserted. Foreclosure is strict:
options present before are absent after, with wealth and
rights unchanged -- the mechanism inside the Wave VIII
core theorem. Composition: Stages 2017 dominance, 2020
Omega and `omega_mono`, 2019 exercise legs.

**Status: PARTIAL (conditional).** Decisions are stipulated
profile transformations; who decides, under what authority
and contestability (Waves IV/VII, Stages 1837-1852), and
whether a real decision moves these determinants, are
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- Grant institutional access: A rises by n, every other
determinant unchanged. -/
def expandAccess (d : OptionDeterminants) (n : Nat) :
    OptionDeterminants :=
  { d with access := d.access + n }

/-- Withdraw institutional access: A falls to 0, every
other determinant -- wealth included -- unchanged. -/
def forecloseAccess (d : OptionDeterminants) :
    OptionDeterminants :=
  { d with access := 0 }

/-- Access-poor profile: canonical except A = 0. -/
def accessPoorDeterminants : OptionDeterminants :=
  ⟨30, 10, 10, 0, 10, 30⟩

/-- Expansion preserves every option, generally: granting
access determinant-dominates the prior profile, so Omega
only grows (Stage 2020 monotonicity). -/
theorem omega_expandAccess (d : OptionDeterminants)
    (n : Nat) (o : FutureOption)
    (ho : o ∈ Omega d) : o ∈ Omega (expandAccess d n) := by
  apply omega_mono _ o ho
  refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_,
    Nat.le_refl _, Nat.le_refl _⟩
  simp [expandAccess]

/-- Foreclosure removes invest and borrow for every
profile, generally: both need A at threshold 10 and the
decision sets A to 0. Wealth is untouched. -/
theorem omega_forecloseAccess (d : OptionDeterminants) :
    FutureOption.invest ∉ Omega (forecloseAccess d) ∧
      FutureOption.borrow ∉ Omega (forecloseAccess d) ∧
      (forecloseAccess d).wealth = d.wealth := by
  refine ⟨by simp [Omega, allOptions, availableBool,
      forecloseAccess],
    by simp [Omega, allOptions, availableBool,
      forecloseAccess],
    rfl⟩

/-- Headline (PARTIAL as a stage, proved in-model):
granting access 10 to the access-poor profile gains
invest and borrow, reaching all six options; withdrawing
the farmer's access strictly forecloses invest and borrow
while wait, train and appeal remain and wealth is
unchanged at 30. -/
theorem optionExpansionAndForeclosure2021_canonical_check_PARTIAL :
    FutureOption.invest ∉ Omega accessPoorDeterminants ∧
      FutureOption.borrow ∉ Omega accessPoorDeterminants ∧
      Omega (expandAccess accessPoorDeterminants 10) =
        allOptions ∧
      FutureOption.invest ∈ Omega farmerProfile.determinants ∧
      FutureOption.invest ∉
        Omega (forecloseAccess farmerProfile.determinants) ∧
      FutureOption.wait ∈
        Omega (forecloseAccess farmerProfile.determinants) ∧
      (forecloseAccess farmerProfile.determinants).wealth =
        30 := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, rfl⟩

/-- Witness (Test A): expansion and foreclosure on the
canonical farmer determinants, composed with Stage 2019
exercise: after foreclosure the farmer still holds the
formal right but cannot exercise at access threshold 10. -/
theorem witness_2021 :
    Omega (expandAccess accessPoorDeterminants 10) =
        allOptions ∧
      FutureOption.borrow ∉
        Omega (forecloseAccess farmerProfile.determinants) ∧
      HasFormalRight farmerProfile 10 ∧
      ¬ CanExercise
          ⟨farmer, ActorKind.individual,
            forecloseAccess farmerProfile.determinants⟩
          10 10 10 :=
  ⟨optionExpansionAndForeclosure2021_canonical_check_PARTIAL.2.2.1,
    (omega_forecloseAccess farmerProfile.determinants).2.1,
    capability_leg_drop_NEGATIVE.2.2.2.2.1,
    by decide⟩

/-- NEGATIVE (Test B, dropped hypothesis named: access).
Drop access and no wealth restores borrow: at wealth 100
with A = 0, borrow and invest stay foreclosed. Wealth
expansion does not substitute for the access leg. -/
theorem foreclosure_leg_drop_NEGATIVE :
    FutureOption.borrow ∉ Omega ⟨100, 10, 10, 0, 10, 30⟩ ∧
      FutureOption.invest ∉ Omega ⟨100, 10, 10, 0, 10, 30⟩ ∧
      FutureOption.borrow ∈ Omega ⟨100, 10, 10, 10, 10, 30⟩ := by
  refine ⟨by decide, by decide, by decide⟩

/-- Hollow audit (Test D): foreclosure is not a supplied
field. Same profile; the access decision alone flips
invest membership in Omega. -/
theorem foreclosure_not_supplied_hollow :
    FutureOption.invest ∈ Omega farmerProfile.determinants ∧
      FutureOption.invest ∉
        Omega (forecloseAccess farmerProfile.determinants) ∧
      Omega farmerProfile.determinants ≠
        Omega (forecloseAccess farmerProfile.determinants) := by
  refine ⟨by decide, by decide, by decide⟩

end PowerDistribution

/-- General headline (Stage 2021, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `optionExpansionAndForeclosure2021_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem optionExpansionAndForeclosure2021_PARTIAL :
    (∀ (d : OptionDeterminants) (n : Nat) (o : FutureOption),
      o ∈ Omega d → o ∈ Omega (expandAccess d n)) ∧
    (∀ d : OptionDeterminants,
      FutureOption.invest ∉ Omega (forecloseAccess d) ∧
      FutureOption.borrow ∉ Omega (forecloseAccess d) ∧
      (forecloseAccess d).wealth = d.wealth) :=
  ⟨fun d n o ho => omega_expandAccess d n o ho,
   fun d => omega_forecloseAccess d⟩

#print axioms PowerDistribution.omega_expandAccess
#print axioms PowerDistribution.omega_forecloseAccess
#print axioms PowerDistribution.optionExpansionAndForeclosure2021_canonical_check_PARTIAL
#print axioms PowerDistribution.optionExpansionAndForeclosure2021_PARTIAL
#print axioms PowerDistribution.witness_2021
#print axioms PowerDistribution.foreclosure_leg_drop_NEGATIVE
#print axioms PowerDistribution.foreclosure_not_supplied_hollow
