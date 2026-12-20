/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CapabilityVsFormalRights2019

/-!
# Individual feasible option set (Stage 2020, Wave VIII)

Plan: model the future actions realistically available to
an individual,

  Omega_{i,t} = f(W, R, C, A, H, T)

W resources/wealth, R rights, C capabilities, A
institutional access, H health/material conditions, T
time/risk-bearing capacity. More options are not assumed
to mean a better life; Omega measures the scope of
feasible action. Each determinant is load-bearing for a
named option, proved by dropping it. Composition: Stage
2017 determinants and dominance (monotonicity of Omega),
Stage 2019 rights/capability separation inside the option
thresholds, Stage 1996 temporal bridge -- waiting in
Omega tracks `CanWait` at the canonical expense level;
`FeasibleOptions` (1996) is bridged, not redefined or
identified with Omega.

**Status: PARTIAL (conditional).** Option thresholds are
stipulated indices; deriving them from prices, contracts,
health and institutions, and any welfare reading of Omega
size, are OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- Future actions whose feasibility Omega records. -/
inductive FutureOption where
  | wait
  | sellNow
  | invest
  | borrow
  | train
  | appeal
  deriving DecidableEq, Repr

/-- Availability of each option from the six determinants:
wait needs T, sellNow needs R, invest needs W and A,
borrow needs R and A, train needs C and H, appeal needs
R and C. Every determinant is load-bearing. -/
def availableBool (d : OptionDeterminants)
    (o : FutureOption) : Bool :=
  match o with
  | FutureOption.wait => decide (10 ≤ d.time)
  | FutureOption.sellNow => decide (1 ≤ d.rights)
  | FutureOption.invest =>
      decide (20 ≤ d.wealth) && decide (10 ≤ d.access)
  | FutureOption.borrow =>
      decide (10 ≤ d.rights) && decide (10 ≤ d.access)
  | FutureOption.train =>
      decide (10 ≤ d.capability) && decide (10 ≤ d.health)
  | FutureOption.appeal =>
      decide (10 ≤ d.rights) && decide (10 ≤ d.capability)

/-- All recorded future options. -/
def allOptions : List FutureOption :=
  [FutureOption.wait, FutureOption.sellNow,
    FutureOption.invest, FutureOption.borrow,
    FutureOption.train, FutureOption.appeal]

/-- Omega: the feasible option set of a determinant
profile, derived by the thresholds, never supplied. -/
def Omega (d : OptionDeterminants) : List FutureOption :=
  allOptions.filter (availableBool d)

/-- Omega along a dated determinant path: Omega_{i,t}
for the profile the path assigns at date t. -/
def OmegaAt (path : Nat → OptionDeterminants) (t : Nat) :
    List FutureOption :=
  Omega (path t)

/-- Availability is monotone in the determinants,
generally: dominance (Stage 2017) preserves every
available option. -/
theorem availableBool_mono {a b : OptionDeterminants}
    (h : DeterminantDominates b a) (o : FutureOption)
    (ho : availableBool a o = true) :
    availableBool b o = true := by
  obtain ⟨hW, hR, hC, hA, hH, hT⟩ := h
  cases o <;> simp [availableBool] at ho ⊢ <;> omega

/-- Omega is monotone under dominance, generally: a
dominating profile's feasible set includes the dominated
profile's. Expansion and foreclosure (Stage 2021) are
this theorem applied to named decisions. -/
theorem omega_mono {a b : OptionDeterminants}
    (h : DeterminantDominates b a) (o : FutureOption)
    (ho : o ∈ Omega a) : o ∈ Omega b := by
  simp [Omega] at ho ⊢
  exact ⟨ho.1, availableBool_mono h o ho.2⟩

/-- Determinants of a Stage 1996 temporal household:
reserves as W and T, canonical other legs. Bridge object,
not an identification of the two option notions. -/
def temporalDeterminants (h : TemporalHousehold) :
    OptionDeterminants :=
  ⟨h.reserves, 10, 10, 10, 10, h.reserves⟩

/-- Temporal bridge: at canonical expenses 10, waiting is
in Omega exactly when the household can wait one period
(Stage 1996 `CanWait`). -/
theorem omega_wait_iff_canWait (h : TemporalHousehold)
    (hexp : h.expenses = 10) :
    (FutureOption.wait ∈ Omega (temporalDeterminants h)) ↔
      CanWait h 1 := by
  simp [Omega, allOptions, availableBool,
    temporalDeterminants, CanWait, hexp]

/-- Headline (PARTIAL as a stage, proved in-model): the
farmer's Omega is all six options; the pressed profile's
Omega loses wait and invest and keeps sellNow, borrow,
train and appeal -- same rights, capability, access and
health, less wealth and time, smaller feasible future. -/
theorem individualFeasibleOptionSet2020_canonical_check_PARTIAL :
    Omega farmerProfile.determinants = allOptions ∧
      Omega pressedProfile.determinants =
        [FutureOption.sellNow, FutureOption.borrow,
          FutureOption.train, FutureOption.appeal] ∧
      FutureOption.invest ∈ Omega farmerProfile.determinants ∧
      FutureOption.invest ∉ Omega pressedProfile.determinants ∧
      FutureOption.wait ∉ Omega pressedProfile.determinants := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide⟩

/-- Witness (Test A): headline on the canonical path with
the 1996 bridge -- reserve household can wait and refuse
(1996), wait is in its bridged Omega; pressed household
must sell now (1996) and wait is outside its Omega. -/
theorem witness_2020 :
    Omega farmerProfile.determinants = allOptions ∧
      CanWait reserveHousehold 3 ∧
      FutureOption.wait ∈
        Omega (temporalDeterminants reserveHousehold) ∧
      MustSellNow pressedHousehold ∧
      FutureOption.wait ∉
        Omega (temporalDeterminants pressedHousehold) :=
  ⟨individualFeasibleOptionSet2020_canonical_check_PARTIAL.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.1,
    (omega_wait_iff_canWait reserveHousehold rfl).2
      (by decide),
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.2.1,
    by decide⟩

/-- NEGATIVE (Test B, dropped hypothesis named per
determinant): from the farmer determinants, dropping W
below 20 removes invest, R to 0 removes sellNow, C to 0
removes train, A to 0 removes borrow, H to 0 removes
train, T below 10 removes wait. No determinant is inert;
Omega is f(W, R, C, A, H, T) with every argument used. -/
theorem omega_determinant_drop_NEGATIVE :
    FutureOption.invest ∉
        Omega { farmerProfile.determinants with
          wealth := 0 } ∧
      FutureOption.sellNow ∉
        Omega { farmerProfile.determinants with
          rights := 0 } ∧
      FutureOption.train ∉
        Omega { farmerProfile.determinants with
          capability := 0 } ∧
      FutureOption.borrow ∉
        Omega { farmerProfile.determinants with
          access := 0 } ∧
      FutureOption.train ∉
        Omega { farmerProfile.determinants with
          health := 0 } ∧
      FutureOption.wait ∉
        Omega { farmerProfile.determinants with
          time := 0 } := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Hollow audit (Test D): Omega is not a supplied field.
Same determinants except time; Omega flips on wait. -/
theorem omega_not_supplied_hollow :
    FutureOption.wait ∈ Omega ⟨30, 10, 10, 10, 10, 30⟩ ∧
      FutureOption.wait ∉ Omega ⟨30, 10, 10, 10, 10, 5⟩ ∧
      Omega ⟨30, 10, 10, 10, 10, 30⟩ ≠
        Omega ⟨30, 10, 10, 10, 10, 5⟩ := by
  refine ⟨by decide, by decide, by decide⟩

end PowerDistribution

/-- General headline (Stage 2020, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `individualFeasibleOptionSet2020_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem individualFeasibleOptionSet2020_PARTIAL {a b : OptionDeterminants}
    (h : DeterminantDominates b a) (o : FutureOption) (ho : o ∈ Omega a) :
    o ∈ Omega b :=
  omega_mono h o ho

#print axioms PowerDistribution.availableBool_mono
#print axioms PowerDistribution.omega_mono
#print axioms PowerDistribution.omega_wait_iff_canWait
#print axioms PowerDistribution.individualFeasibleOptionSet2020_canonical_check_PARTIAL
#print axioms PowerDistribution.individualFeasibleOptionSet2020_PARTIAL
#print axioms PowerDistribution.witness_2020
#print axioms PowerDistribution.omega_determinant_drop_NEGATIVE
#print axioms PowerDistribution.omega_not_supplied_hollow
