/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerTargetAndDomain1963
import MaterialPowerCapstone1976
import EpistemicPowerCapstone1984
import ContractualLegalPower1985
import ConstitutionalRulemakingPower1986
import EndogenousRuleTransition1872
import SocialTemporalPowerCapstone2000
import PowerTaxonomyCapstone1968

/-!
# Power conversion relation (Stage 2001, Wave VI)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave VI, read verbatim
entire with ROIE_SPECIFICATION.md): define formal relationships
between different power domains. Objective of the wave:
establish how one form of power can be converted into another.
Item-by-item: 2001 conversion relation, 2002 material to
financial, 2003 wealth to institutional (composing Stages
1869-1872, the L8 converter), 2004 information to access, 2005
verification to recognition, 2006 institutional to economic,
2007 cross-domain feedback `P_{t+1} = Phi(P, X, R, U, eps)` over
a multidimensional profile with no total score and partial-order
comparison only, 2008 capstone. Critical constraint of the
wave: conversion is not automatic; counterexamples where a
channel is blocked are required results, not failures (plan
Part III.6, Part IV theorem 5, Part VII negative tests).

A conversion channel names holder, source domain, target
domain and mechanism (Stage 1963 `PowerDomain` /
`PowerMechanism`, reused, not redefined) plus three operative
conditions: the source position is actually held, the channel
is institutionally operative in the target domain, and no
countervailing block closes it. Conversion holds exactly when
all three hold; the gain is the channel amount under conversion
and zero otherwise, so a blocked channel converts nothing
however large the amount behind it. Conversion is also not
transitive by definition: two converting channels do not
manufacture a direct channel.

Part V composition: domains, mechanisms, institutions, claims,
contracts and rule versions are the 1813-2000 objects, imported
through the 1976, 1984 and 2000 capstones, the 1985-1986
institutional modules and the 1869-1872 L8 chain; no second
identity, gate, contract or authority system is defined.
Cross-wave joins (rewire 7.5, done): the Stage 2000
social/temporal capstone is imported here and its headline
composed at Stage 2008 as final conjunct; the Stage 1968
taxonomy capstone is imported here so Stage 2007 can bridge
`PowerProfile16` to `DomainProfile` with a translation-loss
audit, the two `bankProfile` definitions bridged explicitly
and no total-power score introduced.

**Status: PARTIAL (conditional).** The relation and its
blocking conditions are proved in-model over stipulated
channels; which real channels exist, their magnitudes and
their normative legitimacy are OPEN. Counts 0
closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PowerConversion

open InstitutionalAccessControl MaterialPower EpistemicPower
  InstitutionalPower PowerArchitecture SocialTemporalPower

/-- A conversion channel between power domains: holder, source
and target domain, mechanism, and the three operative
conditions. Each condition is named so each can be dropped in
the NEGATIVE. Stipulative in-model. -/
structure ConversionChannel where
  holder : Institution
  source : PowerDomain
  target : PowerDomain
  mechanism : PowerMechanism
  sourceHeld : Bool
  operative : Bool
  unblocked : Bool
  amount : Nat
  deriving DecidableEq, Repr

/-- Conversion through a channel holds exactly when the source
position is held, the channel is operative in the target
domain, and no countervailing block closes it. -/
def Converts (c : ConversionChannel) : Prop :=
  c.sourceHeld = true ∧ c.operative = true ∧
    c.unblocked = true

instance (c : ConversionChannel) : Decidable (Converts c) := by
  unfold Converts
  infer_instance

/-- Gain delivered in the target domain: the channel amount
under conversion, zero otherwise. A blocked channel converts
nothing however large the amount. -/
def channelGain (c : ConversionChannel) : Nat :=
  if c.sourceHeld && c.operative && c.unblocked then c.amount
  else 0

/-- Canonical converting channel: the bank's productive-domain
position converts into financial influence through gatekeeping
(Stages 1971/1975 on the same path). -/
def materialFinancialChannel : ConversionChannel :=
  ⟨bank, PowerDomain.productive, PowerDomain.financial,
    PowerMechanism.gatekeepingExclusion, true, true, true, 4⟩

/-- Blocked channel: the bank's ownership position does not
convert directly into constitutional rule-making; the
countervailing block (Stages 1870-1871) closes it, amount 10
notwithstanding. Conversion is not automatic. -/
def wealthRuleChannel : ConversionChannel :=
  ⟨bank, PowerDomain.ownership,
    PowerDomain.constitutionalRulemaking,
    PowerMechanism.incentivesRewards, true, true, false, 10⟩

/-- Converting epistemic channel: classification converts into
financial access through the operative bank gate (Stage 1980). -/
def classificationAccessChannel : ConversionChannel :=
  ⟨bank, PowerDomain.classificatory, PowerDomain.financial,
    PowerMechanism.gatekeepingExclusion, true, true, true, 3⟩

/-- Direct productive-to-rule-making channel, blocked at the
operative leg: no direct channel is operative even though
productive-to-financial and classificatory-to-financial
channels convert. Conversion is not transitive by definition. -/
def directRuleChannel : ConversionChannel :=
  ⟨bank, PowerDomain.productive,
    PowerDomain.constitutionalRulemaking,
    PowerMechanism.dependencyWithholding, true, false, true, 7⟩

/-- General theorem: a converting channel delivers exactly its
amount in the target domain. -/
theorem gain_of_converts (c : ConversionChannel)
    (h : Converts c) : channelGain c = c.amount := by
  unfold channelGain Converts at *
  simp only [h.1, h.2.1, h.2.2, Bool.and_true, ↓reduceIte]

/-- General theorem: if any one condition fails, the gain is
zero, whatever the amount. -/
theorem gain_zero_of_blocked (c : ConversionChannel)
    (h : c.sourceHeld = false ∨ c.operative = false ∨
      c.unblocked = false) :
    channelGain c = 0 := by
  unfold channelGain
  rcases h with h | h | h <;> simp [h]

/-- Headline (PARTIAL as a stage, proved in-model): the
material-to-financial and classification-to-access channels
convert with gains 4 and 3 on the canonical path, composed
with the Stage 1975 conversion conditions and the Stage 1984
operative-gate access denial; the wealth-to-rule-making
channel is blocked and gains 0 despite amount 10, and no
direct productive-to-rule-making channel converts, so
conversion is conditional and non-transitive here. -/
theorem powerConversionRelation2001_PARTIAL :
    Converts materialFinancialChannel ∧
      channelGain materialFinancialChannel = 4 ∧
      Converts classificationAccessChannel ∧
      channelGain classificationAccessChannel = 3 ∧
      ¬ Converts wealthRuleChannel ∧
      channelGain wealthRuleChannel = 0 ∧
      wealthRuleChannel.amount >
        materialFinancialChannel.amount ∧
      ¬ Converts directRuleChannel ∧
      ConvertsToInfluence bankFinancingConversion ∧
      accessUnder true bankClassify farmerData = false ∧
      ruleWritingWeight bankResources = 15 := by
  refine ⟨by decide,
    gain_of_converts _ (by decide), by decide,
    gain_of_converts _ (by decide), by decide,
    gain_zero_of_blocked _ (Or.inr (Or.inr rfl)), by decide,
    by decide, materialPowerConversion1975_canonical_check_PARTIAL.1,
    epistemicPowerCapstone1984_PARTIAL.2.2.2.2.2.1,
    ruleWritingInfluence1869_PARTIAL.2.2.1⟩

/-- Witness (Test A): the converting channel applied end to
end -- bank holder, productive source, financial target,
gain 4, withholding blocks output 2 to 0 (Stage 1975). -/
theorem witness_2001 :
    materialFinancialChannel.holder = bank ∧
      materialFinancialChannel.source =
        PowerDomain.productive ∧
      materialFinancialChannel.target = PowerDomain.financial ∧
      channelGain materialFinancialChannel = 4 ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity true = 0 ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity false = 2 :=
  ⟨rfl, rfl, rfl, powerConversionRelation2001_PARTIAL.2.1,
    witness_1975.2.1, witness_1975.1⟩

/-- NEGATIVE (Test B, each named condition dropped in turn):
drop the source position, operativity, or the unblocked leg
and the same channel gains 0; the blocked wealth channel
already gains 0 at amount 10. Resource possession does not
automatically create authority (plan Part VII). -/
theorem conversion_not_automatic_NEGATIVE :
    channelGain { materialFinancialChannel with
        sourceHeld := false } = 0 ∧
      channelGain { materialFinancialChannel with
        operative := false } = 0 ∧
      channelGain { materialFinancialChannel with
        unblocked := false } = 0 ∧
      channelGain wealthRuleChannel = 0 ∧
      ¬ Converts wealthRuleChannel ∧
      ruleInfluence bank = 0 :=
  ⟨gain_zero_of_blocked _ (Or.inl rfl),
    gain_zero_of_blocked _ (Or.inr (Or.inl rfl)),
    gain_zero_of_blocked _ (Or.inr (Or.inr rfl)),
    powerConversionRelation2001_PARTIAL.2.2.2.2.2.1,
    powerConversionRelation2001_PARTIAL.2.2.2.2.1,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Hollow audit (Test D): gain is not the amount field. The
same holder, domains, mechanism and amount 4 gain 4 unblocked
and 0 blocked; only the conditions flip the conclusion. -/
theorem gain_not_amount_hollow :
    channelGain materialFinancialChannel = 4 ∧
      channelGain { materialFinancialChannel with
          unblocked := false } = 0 ∧
      ({ materialFinancialChannel with
          unblocked := false }).amount =
        materialFinancialChannel.amount ∧
      channelGain wealthRuleChannel = 0 ∧
      wealthRuleChannel.amount = 10 :=
  ⟨powerConversionRelation2001_PARTIAL.2.1,
    conversion_not_automatic_NEGATIVE.2.2.1, rfl,
    powerConversionRelation2001_PARTIAL.2.2.2.2.2.1, rfl⟩

/-- Bridge witness (Test A): Stage 2000 social/temporal
headline applied -- agenda power, coalition counterpower --
beside a converting channel on the same path. -/
theorem social2000_conversion_bridge_witness :
    AgendaPower canonicalAgenda ∧
      Counterpower canonicalCoalition ∧
      Converts materialFinancialChannel :=
  ⟨socialTemporalPowerCapstone2000_PARTIAL.1,
    socialTemporalPowerCapstone2000_PARTIAL.2.2.2.2.2.2.2.2.2.2.1,
    powerConversionRelation2001_PARTIAL.1⟩

/-- Bridge NEGATIVE (Test B, dropped hypotheses named: agenda
slot, channel unblocked leg). Same model: agenda exceeds
scarcity with one slot fewer; the blocked wealth channel
converts nothing. -/
theorem social2000_conversion_bridge_NEGATIVE :
    ¬ AgendaPower ⟨bank,
        [Issue.financingAccess, Issue.ruleAmendment], 1⟩ ∧
      channelGain wealthRuleChannel = 0 ∧
      ¬ Counterpower aloneCoalition :=
  ⟨agenda_leg_drop_NEGATIVE.1,
    powerConversionRelation2001_PARTIAL.2.2.2.2.2.1,
    counterpower_leg_drop_NEGATIVE.1⟩

/-- Bridge hollow audit (Test D): attendance flips with the
setter and gain flips with the unblocked leg, holder and
issues fixed. -/
theorem social2000_conversion_bridge_hollow :
    Attended alternativeAgenda Issue.herdHealth ∧
      ¬ Attended canonicalAgenda Issue.herdHealth ∧
      channelGain materialFinancialChannel = 4 ∧
      channelGain { materialFinancialChannel with
          unblocked := false } = 0 :=
  ⟨agenda_not_supplied_hollow.1, agenda_not_supplied_hollow.2.1,
    gain_not_amount_hollow.1, gain_not_amount_hollow.2.1⟩

end PowerConversion

#print axioms PowerConversion.social2000_conversion_bridge_witness
#print axioms PowerConversion.social2000_conversion_bridge_NEGATIVE
#print axioms PowerConversion.social2000_conversion_bridge_hollow
#print axioms PowerConversion.gain_of_converts
#print axioms PowerConversion.gain_zero_of_blocked
#print axioms PowerConversion.powerConversionRelation2001_PARTIAL
#print axioms PowerConversion.witness_2001
#print axioms PowerConversion.conversion_not_automatic_NEGATIVE
#print axioms PowerConversion.gain_not_amount_hollow
