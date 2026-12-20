/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerDistributionAcrossActors2017

/-!
# Within-group and between-group power (Stage 2018, Wave VIII)

Plan: distinguish distribution inside groups from
differences between groups. Equal group totals can hide
unequal within-group distribution, and uniform groups can
differ between groups; neither leg implies the other.
Composition: Stage 2017 profiles, dominance and
`totalWealth` on the same canonical actors. Part VII
negative: aggregate equality does not imply distributional
equality, inside or between groups.

**Status: PARTIAL (conditional).** Group arithmetic proved
in-model over supplied membership and determinant indices;
group formation, membership endogeneity and measurement
are OPEN. Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- A group of actor profiles. Membership supplied, not
derived; no field states any distribution conclusion. -/
structure PowerGroup where
  label : Nat
  members : List ActorPowerProfile
  deriving DecidableEq, Repr

/-- Group aggregate wealth (Stage 2017 aggregation). -/
def groupWealth (g : PowerGroup) : Nat :=
  totalWealth g.members

/-- Uniform within-group wealth distribution. -/
def UniformWithin (g : PowerGroup) : Prop :=
  ∀ p ∈ g.members, ∀ q ∈ g.members,
    p.determinants.wealth = q.determinants.wealth

instance (g : PowerGroup) : Decidable (UniformWithin g) :=
  inferInstanceAs (Decidable
    (∀ p ∈ g.members, ∀ q ∈ g.members,
      p.determinants.wealth = q.determinants.wealth))

/-- Profile with given actor and wealth, canonical other
determinants, for group exhibits. -/
def wealthProfile (a : Actor) (w : Nat) :
    ActorPowerProfile :=
  ⟨a, ActorKind.individual, ⟨w, 10, 10, 10, 10, 30⟩⟩

/-- Unequal inside, total 100. -/
def groupUnequal : PowerGroup :=
  ⟨1, [wealthProfile farmer 60, wealthProfile ⟨2⟩ 40]⟩

/-- Uniform inside, same total 100. -/
def groupUniform : PowerGroup :=
  ⟨2, [wealthProfile farmer 50, wealthProfile ⟨2⟩ 50]⟩

/-- Uniform inside, lower total 40. -/
def groupUniformLow : PowerGroup :=
  ⟨3, [wealthProfile farmer 20, wealthProfile ⟨2⟩ 20]⟩

/-- Decomposition, generally: aggregate wealth of a joined
distribution is the sum of the parts. Aggregation
decomposes; distribution does not follow from it. -/
theorem totalWealth_append (a b : List ActorPowerProfile) :
    totalWealth (a ++ b) = totalWealth a + totalWealth b := by
  simp [totalWealth, List.map_append, List.sum_append]

/-- Headline (PARTIAL as a stage, proved in-model):
equal between-group totals (100 = 100) with unequal
within-group distribution in one group and uniform in the
other; and uniform within both groups with unequal
between-group totals (100 against 40). Within and between
are independent legs. -/
theorem withinGroupAndBetweenGroupPower2018_canonical_check_PARTIAL :
    groupWealth groupUnequal = groupWealth groupUniform ∧
      ¬ UniformWithin groupUnequal ∧
      UniformWithin groupUniform ∧
      UniformWithin groupUniformLow ∧
      groupWealth groupUniform ≠ groupWealth groupUniformLow ∧
      groupUnequal.members.length =
        groupUniform.members.length := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, rfl⟩

/-- Witness (Test A): Stage 2017 distribution decomposed
into its first two and last two profiles by the general
decomposition theorem, with the farmer dominating the
pressed profile inside the first part. -/
theorem witness_2018 :
    totalWealth distribution2017 =
        totalWealth [farmerProfile, pressedProfile] +
          totalWealth [firmProfile, institutionProfile] ∧
      DeterminantDominates farmerProfile.determinants
        pressedProfile.determinants ∧
      groupWealth groupUnequal = 100 :=
  ⟨totalWealth_append [farmerProfile, pressedProfile]
      [firmProfile, institutionProfile],
    powerDistributionAcrossActors2017_canonical_check_PARTIAL.2.2.2.1,
    by decide⟩

/-- NEGATIVE (Test B, dropped hypothesis named:
uniformity). Drop within-group uniformity and equal
between-group totals coexist with a 60/40 split; drop
between-group equality and uniformity coexists with a
100/40 gap. Neither aggregate leg certifies the other. -/
theorem group_leg_drop_NEGATIVE :
    groupWealth groupUnequal = groupWealth groupUniform ∧
      ¬ UniformWithin groupUnequal ∧
      UniformWithin groupUniform ∧
      UniformWithin groupUniformLow ∧
      groupWealth groupUniformLow < groupWealth groupUniform := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide⟩

/-- Hollow audit (Test D): uniformity is not a supplied
field. Same actors, same group total 100; the member
wealths alone flip uniformity. -/
theorem group_not_supplied_hollow :
    UniformWithin groupUniform ∧
      ¬ UniformWithin groupUnequal ∧
      groupWealth groupUniform = groupWealth groupUnequal := by
  refine ⟨by decide, by decide, by decide⟩

end PowerDistribution

#print axioms PowerDistribution.totalWealth_append
#print axioms PowerDistribution.withinGroupAndBetweenGroupPower2018_canonical_check_PARTIAL
#print axioms PowerDistribution.witness_2018
#print axioms PowerDistribution.group_leg_drop_NEGATIVE
#print axioms PowerDistribution.group_not_supplied_hollow
