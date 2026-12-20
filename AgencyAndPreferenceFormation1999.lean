/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CollectiveActionAndCounterpower1998

/-!
# Agency and preference formation (Stage 1999, Wave V)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave V):
distinguish imposed options from preferences and voluntary
decisions -- power within and power over, in the plan's
Part I.2 modes. The farmer ranks keeping the herd first;
where keeping, cooperative share and selling are all
feasible, keeping is a voluntary choice. Where temporal
pressure (Stage 1996) leaves immediate sale as the only
feasible option, selling is imposed, and observing the sale
does not reveal a preference for selling: the same chosen
option is voluntary under one feasible set and imposed
under another, with the preference ranking unchanged.
Revealed choice under constraint is not preference.

Overlap audit (exact): reuses Stage 1996
`FeasibleOptions`/`pressedHousehold`/`reserveHousehold`,
Stages 1993-1998 path. No prior preference, ranking or
voluntary-choice type exists in 1813-1998, so
`ChoiceOption`/`PreferenceProfile` are new and named here;
no duplicate option-set type -- the temporal option list is
bridged, not redefined (plan Part V). Part VII negatives:
a legal right to choose does not imply practical agency
when the feasible set is a singleton; observed choice does
not establish preference or legitimacy.

**Status: PARTIAL (conditional).** Ranking and feasible-set
logic proved in-model over a supplied ranking; how
preferences form, adapt or are manipulated is OPEN -- this
stage separates the concepts, it does not explain formation.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace SocialTemporalPower

open InstitutionalAccessControl EpistemicPower InstitutionalPower

/-- Options the farmer may face over the herd. -/
inductive ChoiceOption where
  | keepHerd
  | cooperativeShare
  | sellHerd
  deriving DecidableEq, Repr

/-- A preference profile: options ranked most preferred
first. Supplied, not derived; formation is OPEN. -/
structure PreferenceProfile where
  ranking : List ChoiceOption
  deriving DecidableEq, Repr

/-- The most preferred option is the head of the ranking. -/
def Preferred (p : PreferenceProfile) (o : ChoiceOption) :
    Prop :=
  p.ranking.head? = some o

instance (p : PreferenceProfile) (o : ChoiceOption) :
    Decidable (Preferred p o) :=
  inferInstanceAs (Decidable (p.ranking.head? = some o))

/-- Voluntary choice: feasible, and the most preferred
option -- agency exercised, not merely an outcome observed. -/
def VoluntaryChoice (p : PreferenceProfile)
    (feasible : List ChoiceOption) (chosen : ChoiceOption) :
    Prop :=
  chosen ∈ feasible ∧ Preferred p chosen

instance (p : PreferenceProfile) (f : List ChoiceOption)
    (o : ChoiceOption) : Decidable (VoluntaryChoice p f o) :=
  inferInstanceAs (Decidable (o ∈ f ∧ Preferred p o))

/-- Imposed choice: the feasible set is exactly the chosen
option; nothing else was available to choose. -/
def ImposedChoice (feasible : List ChoiceOption)
    (chosen : ChoiceOption) : Prop :=
  feasible = [chosen]

instance (f : List ChoiceOption) (o : ChoiceOption) :
    Decidable (ImposedChoice f o) :=
  inferInstanceAs (Decidable (f = [o]))

/-- Canonical ranking: keep, then cooperative share, then
sell. -/
def canonicalPreferences : PreferenceProfile :=
  ⟨[ChoiceOption.keepHerd, ChoiceOption.cooperativeShare,
    ChoiceOption.sellHerd]⟩

/-- Full feasible set where temporal pressure is absent. -/
def fullFeasible : List ChoiceOption :=
  [ChoiceOption.keepHerd, ChoiceOption.cooperativeShare,
    ChoiceOption.sellHerd]

/-- Voluntary choice implies feasibility and preference,
generally; neither leg is created by the choice itself. -/
theorem voluntary_imp_feasible_preferred
    {p : PreferenceProfile} {f : List ChoiceOption}
    {o : ChoiceOption} (h : VoluntaryChoice p f o) :
    o ∈ f ∧ Preferred p o := h

/-- Headline (PARTIAL as a stage, proved in-model): keeping
is voluntary under the full feasible set; selling is
imposed under the singleton feasible set and is not
voluntary there, while keeping remains most preferred --
imposed option distinguished from preference. -/
theorem agencyAndPreferenceFormation1999_canonical_check_PARTIAL :
    VoluntaryChoice canonicalPreferences fullFeasible
        ChoiceOption.keepHerd ∧
      ImposedChoice [ChoiceOption.sellHerd]
        ChoiceOption.sellHerd ∧
      ¬ VoluntaryChoice canonicalPreferences
          [ChoiceOption.sellHerd] ChoiceOption.sellHerd ∧
      Preferred canonicalPreferences ChoiceOption.keepHerd ∧
      FeasibleOptions pressedHousehold =
        [TemporalOption.sellNow] :=
  ⟨⟨by decide, by decide⟩, rfl, by decide, by decide,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.2.2.2.2⟩

/-- Witness (Test A): headline applied on the common path --
voluntary keeping with reserves (1996), imposed selling
under pressure, coalition counterpower (1998) as the
collective route that can widen the feasible set. -/
theorem witness_1999 :
    VoluntaryChoice canonicalPreferences fullFeasible
        ChoiceOption.keepHerd ∧
      MustSellNow pressedHousehold ∧
      Counterpower canonicalCoalition ∧
      NormAccepted canonicalNorms
        Conduct.cooperativeOwnership :=
  ⟨agencyAndPreferenceFormation1999_canonical_check_PARTIAL.1,
    temporalOptionSettingPower1996_canonical_check_PARTIAL.2.2.1,
    collectiveActionAndCounterpower1998_canonical_check_PARTIAL.1,
    culturalNormativePower1994_canonical_check_PARTIAL.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop the
preferred option from the feasible set and keeping is not
voluntary however strong the preference; drop preference
alignment and feasible selling is still not voluntary --
a right to choose among imposed options is not agency
(Part VII). -/
theorem agency_leg_drop_NEGATIVE :
    ¬ VoluntaryChoice canonicalPreferences
        [ChoiceOption.sellHerd] ChoiceOption.keepHerd ∧
      ChoiceOption.sellHerd ∈ fullFeasible ∧
      ¬ VoluntaryChoice canonicalPreferences fullFeasible
          ChoiceOption.sellHerd :=
  ⟨by decide, by decide, by decide⟩

/-- Hollow audit (Test D): voluntariness is not a field of
the chosen option. The same sale is voluntary under a
sell-first ranking and imposed, not voluntary, under the
canonical ranking with the singleton feasible set. -/
theorem agency_not_supplied_hollow :
    VoluntaryChoice ⟨[ChoiceOption.sellHerd,
        ChoiceOption.keepHerd]⟩ fullFeasible
        ChoiceOption.sellHerd ∧
      ¬ VoluntaryChoice canonicalPreferences
          [ChoiceOption.sellHerd] ChoiceOption.sellHerd ∧
      ImposedChoice [ChoiceOption.sellHerd]
        ChoiceOption.sellHerd :=
  ⟨⟨by decide, by decide⟩, by decide, rfl⟩

end SocialTemporalPower

#print axioms SocialTemporalPower.voluntary_imp_feasible_preferred
#print axioms SocialTemporalPower.agencyAndPreferenceFormation1999_canonical_check_PARTIAL
#print axioms SocialTemporalPower.witness_1999
#print axioms SocialTemporalPower.agency_leg_drop_NEGATIVE
#print axioms SocialTemporalPower.agency_not_supplied_hollow
