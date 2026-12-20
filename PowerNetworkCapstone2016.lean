/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalCaptureAndRentExtraction2015

/-!
# Power network capstone (Stage 2016, Wave VII)

Plan: integrate multi-layer concentration and dependency
analysis. One canonical path carries every leg: typed
multilayer edges with the bank financing, classifying and
authorising the farmer (2009), dependency asymmetry with
zero financing outside options against verifier
alternatives (2010), the verifier more central than the
bank while the bank holds authorisation and the critical
gate (2011), financing registration the minimal cut set
composing Stages 1830-1836 (2012), domain-specific shares
with the bank concentrated financially and minor
constitutionally (2013), cross-domain profiles incomparable
with no total score (2014), and capture with rent
extraction composing Stage 1867 and Stages 1873-1880
(2015). No leg is identified with another: centrality is
not control, a cut set is not rent, a domain share is not
effective concentration under capture, and capture is not
rent.

Part V composition: actor, institution, asset, claim,
rule version, gate network and proposals are the
1813-1960 objects, imported through the compiled Stage
1968, 1836 and 1880 capstones; no second identity, gate,
contract or authority system exists in this wave. Part
VII closure: witness, dropped-hypothesis NEGATIVE,
composition and hollow audit per stage, composed here;
causal discipline kept (position, separation and shares
are not causal effects); empirical boundary kept (no real
network, concentration or capture claimed).

Cross-wave join (rewire 7.6, done):
`PowerConversionCapstone2008` is imported in Stage 2009 and
its headline composed as this capstone's final conjunct; no
interface proposition stands in for it, and no 2009-2015
statement changed. Conversion names are qualified
`PowerConversion.` against Wave I profile names.

**Status: PARTIAL (conditional).** Integration proved
in-model; material magnitude, causal influence, normative
legitimacy and empirical adequacy are OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- Exact headline statement of the Stage 2008 power
conversion capstone, composed as this capstone's final
conjunct (rewire 7.6). An abbrev for that statement only;
the proof below is the real Stage 2008 theorem, checked
exact. -/
abbrev PowerConversionCapstone2008Headline : Prop :=
  PowerConversion.Converts PowerConversion.materialFinancialChannel ∧
    PowerConversion.channelGain PowerConversion.wealthRuleChannel = 0 ∧
    PowerConversion.financingThrough PowerConversion.materialFinancialChannel 5 = 5 ∧
    PowerConversion.financingThrough PowerConversion.wealthRuleChannel 5 = 0 ∧
    PowerConversion.institutionalGain 10
        (L8Intervention.conversionCap 2) = 2 ∧
    oversightCapacity canonicalGovernance >
      intervenedWeight bankResources 10
        (L8Intervention.conversionCap 2) ∧
    PowerConversion.accessUnits true employerClassify farmerData = 1 ∧
    PowerConversion.accessUnits true bankClassify farmerData = 0 ∧
    PowerConversion.VerificationRecognised ∧
    PowerConversion.accessUnderRule ruleV1 = 1 ∧
    PowerConversion.accessUnderRule ruleV2 = 0 ∧
    (PowerConversion.Phi PowerConversion.bankProfile 2 1 3 4).productive = 7 ∧
    (PowerConversion.Phi PowerConversion.bankProfile 2 1 3 4).financial = 6 ∧
    ¬ PowerConversion.ProfileDominates PowerConversion.bankProfile PowerConversion.registryProfile ∧
    ¬ PowerConversion.ProfileDominates PowerConversion.registryProfile PowerConversion.bankProfile ∧
    PowerConversion.SocialTemporalCapstone2000Headline

/-- Composition (Test C): the Stage 2008 headline theorem
itself, not a restated interface. -/
theorem power_conversion_capstone2008_composed :
    PowerConversionCapstone2008Headline :=
  PowerConversion.powerConversionCapstone2008_PARTIAL

/-- Bridge witness (Test A): conversion capstone applied --
material channel converts, feedback raises the productive
coordinate -- beside verifier edge count. -/
theorem power_conversion_capstone2008_bridge_witness :
    PowerConversion.Converts
        PowerConversion.materialFinancialChannel ∧
      (PowerConversion.Phi PowerConversion.bankProfile
          2 1 3 4).productive = 7 ∧
      countSource verifierObj canonicalTypedEdges = 4 :=
  ⟨power_conversion_capstone2008_composed.1,
    power_conversion_capstone2008_composed.2.2.2.2.2.2.2.2.2.2.2.1,
    multilayerPowerNetwork2009_PARTIAL.2.2.1⟩

/-- Bridge NEGATIVE (Test B, dropped hypotheses named:
channel unblocked leg, edge typing). Same model: blocked
channel gains nothing; collapsed kinds identify financing
with authorising. -/
theorem power_conversion_capstone2008_bridge_NEGATIVE :
    PowerConversion.channelGain
        PowerConversion.wealthRuleChannel = 0 ∧
      collapseRelKind RelKind.finances =
        collapseRelKind RelKind.authorises :=
  ⟨power_conversion_capstone2008_composed.2.1,
    untyped_power_collapse_NEGATIVE.1⟩

/-- Bridge hollow audit (Test D): gain flips with the
unblocked leg; authorisation count is computed from the
typed edge list. -/
theorem power_conversion_capstone2008_bridge_hollow :
    PowerConversion.channelGain
        PowerConversion.materialFinancialChannel = 4 ∧
      PowerConversion.channelGain
          { PowerConversion.materialFinancialChannel with
            unblocked := false } = 0 ∧
      countKind RelKind.authorises canonicalTypedEdges = 1 :=
  ⟨PowerConversion.conversion_capstone_not_supplied_hollow.1,
    PowerConversion.conversion_capstone_not_supplied_hollow.2.1,
    typed_edge_not_supplied_hollow.2.1⟩

/-- Headline (PARTIAL as a stage, proved in-model): the
full power-network profile on one path, each leg the
headline of its stage, composed without identification
between legs and without a total-power score. -/
theorem powerNetworkCapstone2016_PARTIAL :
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
      PowerConversionCapstone2008Headline :=
  ⟨multilayerPowerNetwork2009_PARTIAL.2.2.1,
    powerDependencyAsymmetry2010_PARTIAL.1,
    influenceCentralityVsControl2011_PARTIAL.1,
    influenceCentralityVsControl2011_PARTIAL.2.2.2.2.1,
    institutionalChokepointsAndCutSets2012_PARTIAL.2.2.2.2.2.2.2.1,
    institutionalChokepointsAndCutSets2012_PARTIAL.2.2.2.2.2.2.2.2,
    domainSpecificPowerConcentration2013_PARTIAL.1,
    crossDomainPowerConcentration2014_PARTIAL.2.2.2.1,
    crossDomainPowerConcentration2014_PARTIAL.2.2.2.2.1,
    institutionalCaptureAndRentExtraction2015_PARTIAL.1,
    power_conversion_capstone2008_composed⟩

/-- Witness (Test A): the canonical farmer end-to-end --
claimant of the herd claim, dependent on the bank with no
financing alternative, route through the bank chokepoint,
rent extracted and preferential proposal chosen under
capture, while the verifier is more central and controls
no authorisation. -/
theorem witness_2016 :
    herdClaim.claimant = farmer ∧
      MoreDependent farmerOnBank bankOnFarmer ∧
      Chokepoint canonicalNetwork 7 0 8 ∧
      centrality bankObj < centrality verifierObj ∧
      CaptureWithRent canonicalFinancingGateEconomics
          capturedConfig ∧
      accessRent canonicalFinancingGateEconomics = 12 :=
  ⟨rfl, witness_2010.1, witness_2012.1, witness_2011.1,
    witness_2015.1, witness_1867.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named per leg):
typing dropped, outside options equalised, bypass added,
domain separation dropped, comparability forced,
alternative route added, capture boost dropped -- each
removal breaks exactly its leg on the same model, while
the canonical legs still hold. -/
theorem power_network_leg_drop_NEGATIVE :
    collapseRelKind RelKind.finances =
        collapseRelKind RelKind.authorises ∧
      ¬ MoreDependent ⟨farmerObj, bankObj, 4, 9⟩
          bankOnFarmer ∧
      ¬ Chokepoint canonicalNetworkWithBypass 7 0 8 ∧
      (6 + 2 + 1 + 3 : Rat) / 35 ≠ 3 / 5 ∧
      weightedScore ⟨1, 0, 0⟩ bankShares >
          weightedScore ⟨1, 0, 0⟩ ruleAuthorityShares ∧
      weightedScore ⟨0, 0, 1⟩ bankShares <
          weightedScore ⟨0, 0, 1⟩ ruleAuthorityShares ∧
      ¬ CaptureWithRent ⟨5, 2, 4, true, true⟩
          capturedConfig ∧
      ¬ CaptureWithRent canonicalFinancingGateEconomics
          contestableConfig ∧
      CaptureWithRent canonicalFinancingGateEconomics
          capturedConfig :=
  ⟨untyped_power_collapse_NEGATIVE.1,
    equal_options_no_asymmetry_NEGATIVE.1,
    bypass_destroys_cut_NEGATIVE.2.1,
    aggregate_and_nominal_share_NEGATIVE.1,
    total_score_weighting_NEGATIVE.1,
    total_score_weighting_NEGATIVE.2.1,
    capture_rent_separation_NEGATIVE.2.2.1,
    capture_rent_separation_NEGATIVE.2.2.2.2.2.1,
    institutionalCaptureAndRentExtraction2015_PARTIAL.1⟩

/-- Hollow audit (Test D): no leg is supplied -- typing,
asymmetry, authorisation, cut status, shares, dominance
and capture each flip under a named change while nodes,
claim and proposals stay fixed (stage hollow theorems
composed). -/
theorem power_network_capstone_not_supplied_hollow :
    countKind RelKind.authorises canonicalTypedEdges = 1 ∧
      ¬ MoreDependent ⟨farmerObj, bankObj, 5, 9⟩
          bankOnFarmer ∧
      hasAuthoriseEdge verifierObj
          (⟨verifierObj, farmerObj, RelKind.authorises,
            PowerDomain.financial, false, true, true⟩ ::
            canonicalTypedEdges) = true ∧
      ¬ Chokepoint canonicalNetwork 7 0 6 ∧
      domainShare PowerDomain.financial bank
          (⟨PowerDomain.financial, bank, 6⟩ ::
            canonicalHoldings) = 6 / 8 ∧
      SharesDominate ⟨3 / 5, 1 / 5, 4 / 5⟩
          ruleAuthorityShares ∧
      ¬ CaptureWithRent canonicalFinancingGateEconomics
          contestableConfig :=
  ⟨typed_edge_not_supplied_hollow.2.1,
    asymmetry_not_supplied_hollow.2.1,
    control_not_centrality_field_hollow.1,
    cut_not_node_field_hollow.2.1,
    share_not_holder_field_hollow.1,
    dominance_not_label_hollow.1,
    capture_not_supplied_field_hollow.2.2.1⟩

end PowerNetwork

#print axioms PowerNetwork.power_conversion_capstone2008_composed
#print axioms PowerNetwork.power_conversion_capstone2008_bridge_witness
#print axioms PowerNetwork.power_conversion_capstone2008_bridge_NEGATIVE
#print axioms PowerNetwork.power_conversion_capstone2008_bridge_hollow
#print axioms PowerNetwork.powerNetworkCapstone2016_PARTIAL
#print axioms PowerNetwork.witness_2016
#print axioms PowerNetwork.power_network_leg_drop_NEGATIVE
#print axioms PowerNetwork.power_network_capstone_not_supplied_hollow
