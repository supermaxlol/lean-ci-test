/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MaterialToFinancialPower2002

/-!
# Wealth to institutional influence (Stage 2003, Wave VI)

Plan: model conditions under which concentrated wealth
influences rule-making. This stage composes the L8 converter
of Stages 1869-1872 exactly, and adds no second converter:
unconverted wealth carries zero rule-writing weight at any
level (Stage 1869 `weight_wealth_invariant`,
`wealth_without_conversion_NEGATIVE`); wealth converted into
infrastructure raises weight by exactly the spend (Stage 1869
`convert_raises_weight`); an L8 conversion cap bounds the gain
at the cap while disclosure alone changes no weight (Stage
1870); independent oversight capacity 21 exceeds the capped
weight 17 (Stage 1871); and the endogenous rule transition
adopts rulebook V2 identically at seeker wealth 10, 1000 or 0
under the same procedure (Stage 1872). Concentrated wealth
therefore influences rule-making in this model only through
the conversion leg, only up to the cap, and never as formal
amendment authority, which stays with the rule authority
(Stage 1868/1986). Conversion is not automatic (plan Part
III.6, Part VII; Part V row 1865-1880).

Overlap audit (exact): Stages 1869-1872 composed by theorem
name; Stage 2001 blocked `wealthRuleChannel` is the same
blocking fact stated as a channel, bridged, not identified
with the cap arithmetic. No new wealth, weight or intervention
type is defined.

**Status: PARTIAL (conditional).** The conversion leg and its
cap proved in-model over stipulated stocks; proposal drafting,
adoption politics and legitimacy of any resulting rule are
OPEN (legitimacy OPEN since Stages 1819/1849). Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PowerConversion

open InstitutionalAccessControl MaterialPower EpistemicPower
  InstitutionalPower PowerArchitecture

/-- Institutional-influence gain from converting bank wealth
under an L8 intervention: intervened weight minus starting
weight (Stages 1869-1870 composed, not redefined). -/
def institutionalGain (spend : Nat) (u : L8Intervention) :
    Nat :=
  intervenedWeight bankResources spend u -
    ruleWritingWeight bankResources

/-- General theorem: under a conversion cap, the gain is
exactly the permitted spend when affordable (Stage 1870
`cap_bounds_gain` applied); hence at most the cap. -/
theorem gain_capped (spend cap : Nat)
    (h : min spend cap ≤ bankResources.wealth) :
    institutionalGain spend
        (L8Intervention.conversionCap cap) = min spend cap ∧
      institutionalGain spend
          (L8Intervention.conversionCap cap) ≤ cap := by
  have hgain := (cap_bounds_gain bankResources spend cap h).1
  unfold institutionalGain
  rw [hgain]
  constructor
  · omega
  · have hmin : min spend cap ≤ cap :=
      Nat.min_le_right spend cap
    omega

/-- Headline (PARTIAL as a stage, proved in-model): bank
wealth 10 exceeds registry wealth 2 while bank weight 15 is
below registry weight 16; converting 10 uncapped gains 10 to
weight 25, cap 2 gains exactly 2 to weight 17, disclosure
gains 10 with a record of 10 and no weight reduction;
oversight capacity 21 exceeds the capped weight; the rule
transition adopts V2 at wealth 1000 exactly as at wealth 0;
formal amendment authority stays with the rule authority and
the direct wealth channel of Stage 2001 stays blocked. -/
theorem wealthToInstitutionalInfluence2003_PARTIAL :
    bankResources.wealth > registryResources.wealth ∧
      ruleWritingWeight bankResources <
        ruleWritingWeight registryResources ∧
      institutionalGain 10 L8Intervention.none = 10 ∧
      institutionalGain 10
          (L8Intervention.conversionCap 2) = 2 ∧
      intervenedWeight bankResources 10
          (L8Intervention.conversionCap 2) = 17 ∧
      institutionalGain 10 L8Intervention.disclosure = 10 ∧
      recordedSpend L8Intervention.disclosure 10 = 10 ∧
      oversightCapacity canonicalGovernance = 21 ∧
      oversightCapacity canonicalGovernance >
        intervenedWeight bankResources 10
          (L8Intervention.conversionCap 2) ∧
      gammaRuleTransition canonicalTransitionState =
        rulebookV2 ∧
      gammaRuleTransition
          { canonicalTransitionState with
            seekerResources := ⟨1000, 6, 4, 5⟩ } =
        rulebookV2 ∧
      gammaRuleTransition
          { canonicalTransitionState with
            seekerResources := ⟨0, 6, 4, 5⟩ } =
        rulebookV2 ∧
      ruleInfluence bank = 0 ∧
      ruleInfluence ruleAuthority = 1 ∧
      channelGain wealthRuleChannel = 0 := by
  refine ⟨by decide, by decide, by decide,
    (gain_capped 10 2 (by decide)).1,
    l8InstitutionalInterventions1870_PARTIAL.2.1, by decide,
    rfl, countervailingCapacity1871_PARTIAL.1, by decide,
    endogenousRuleTransition1872_PARTIAL.1,
    endogenousRuleTransition1872_PARTIAL.2.2.2.2.2.2.2.2.2.1,
    endogenousRuleTransition1872_PARTIAL.2.2.2.2.2.2.2.2.2.2,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    powerConversionRelation2001_PARTIAL.2.2.2.2.2.1⟩

/-- Witness (Test A): the L8 leg applied -- cap 2 on spend 10
gains exactly 2 over weight 15, cap monotonicity holds, and
oversight outweighs the capped bank (Stages 1870-1871). -/
theorem witness_2003 :
    institutionalGain 10 (L8Intervention.conversionCap 2) =
        2 ∧
      intervenedWeight bankResources 10
          (L8Intervention.conversionCap 2) ≤
        intervenedWeight bankResources 10
          (L8Intervention.conversionCap 5) ∧
      oversightCapacity canonicalGovernance >
        ruleWritingWeight bankResources ∧
      ParticipatesInRuleFormation bank ∧
      ¬ DisproportionateRuleControl bank :=
  ⟨wealthToInstitutionalInfluence2003_PARTIAL.2.2.2.1,
    witness_1870.2.1,
    countervailingCapacity1871_PARTIAL.2.2.1,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.1,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop
conversion and wealth 100 weighs 0 (Stage 1869); drop
bindingness and cap 10 on spend 4 is exactly no intervention
(Stage 1870); disclosure records without reducing weight.
Wealth does not automatically become rule-making influence. -/
theorem wealth_not_influence_NEGATIVE :
    ruleWritingWeight ⟨100, 0, 0, 0⟩ = 0 ∧
      (⟨100, 0, 0, 0⟩ : ControlResources).wealth >
        bankResources.wealth ∧
      intervenedWeight bankResources 4
          (L8Intervention.conversionCap 10) =
        intervenedWeight bankResources 4
          L8Intervention.none ∧
      intervenedWeight bankResources 10
          L8Intervention.disclosure = 25 ∧
      ¬ Converts wealthRuleChannel :=
  ⟨wealth_without_conversion_NEGATIVE.1,
    wealth_without_conversion_NEGATIVE.2.1,
    nonbinding_cap_no_effect_NEGATIVE.1,
    nonbinding_cap_no_effect_NEGATIVE.2.2.2.1,
    powerConversionRelation2001_PARTIAL.2.2.2.2.1⟩

/-- Hollow audit (Test D): influence is neither wealth nor
amendment authority renamed (Stage 1869 hollow composed):
wealth and weight order bank and registry oppositely, and
equal gain arises only through the conversion arithmetic. -/
theorem influence_not_wealth_hollow :
    bankResources.wealth > registryResources.wealth ∧
      ruleWritingWeight bankResources <
        ruleWritingWeight registryResources ∧
      ruleInfluence registry = 0 ∧
      ruleWritingWeight registryResources = 16 ∧
      institutionalGain 10 (L8Intervention.conversionCap 2) ≠
        institutionalGain 10 L8Intervention.none :=
  ⟨weight_not_wealth_or_amendment_hollow.1,
    weight_not_wealth_or_amendment_hollow.2.1,
    weight_not_wealth_or_amendment_hollow.2.2.2.1,
    weight_not_wealth_or_amendment_hollow.2.2.1, by decide⟩

end PowerConversion

#print axioms PowerConversion.gain_capped
#print axioms PowerConversion.wealthToInstitutionalInfluence2003_PARTIAL
#print axioms PowerConversion.witness_2003
#print axioms PowerConversion.wealth_not_influence_NEGATIVE
#print axioms PowerConversion.influence_not_wealth_hollow
