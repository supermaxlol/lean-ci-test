/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerConversionRelation2001

/-!
# Material to financial power (Stage 2002, Wave VI)

Plan: examine how control over productive assets becomes
financing influence. On the canonical path the conversion runs
through the Stage 2001 channel and the Stage 1971 financing
terms: need within the credit limit is approved in full, need
above it is approved at zero, and withholding the financing
blocks machinery output 2 to 0 (Stage 1975) while title stays
with the registry, which holds title without effective control
(Stage 1974). Asset control becomes financing influence only
through the operative channel; the same asset under a blocked
channel finances nothing, and ownership alone converts to no
financing at all. Conversion is not automatic (plan Part
III.6, Part VII: formal ownership does not automatically imply
operational control).

Overlap audit (exact): Stage 2001 `ConversionChannel` /
`channelGain` / `materialFinancialChannel`, Stage 1971
`approvedFinancing` / `canonicalFinancingTerms`, Stage 1974
title/control legs and Stage 1975 conversion conditions
composed; no new asset, claim or financing type is defined.

**Status: PARTIAL (conditional).** Financing influence proved
in-model over stipulated terms and channel; collateral
valuation, credit assessment in the world and legitimacy of
the terms are OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerConversion

open InstitutionalAccessControl MaterialPower EpistemicPower
  InstitutionalPower PowerArchitecture

/-- Financing delivered through a conversion channel: approved
financing under the canonical terms when the channel converts,
zero when it is blocked. -/
def financingThrough (c : ConversionChannel) (need : Nat) :
    Nat :=
  if c.sourceHeld && c.operative && c.unblocked then
    approvedFinancing canonicalFinancingTerms need
  else 0

/-- General theorem: through a converting channel, financing
equals the Stage 1971 approved amount. -/
theorem financing_of_converts (c : ConversionChannel)
    (need : Nat) (h : Converts c) :
    financingThrough c need =
      approvedFinancing canonicalFinancingTerms need := by
  unfold financingThrough Converts at *
  simp only [h.1, h.2.1, h.2.2, Bool.and_true, ↓reduceIte]

/-- Headline (PARTIAL as a stage, proved in-model): through
the converting material-financial channel, need 5 is financed
in full and need 6 at zero (credit limit binds, Stage 1971);
withholding blocks output while the registry keeps title
without effective control and the bank holds effective
control without title (Stages 1974-1975); through the blocked
wealth channel the same need finances 0. -/
theorem materialToFinancialPower2002_PARTIAL :
    financingThrough materialFinancialChannel 5 = 5 ∧
      financingThrough materialFinancialChannel 6 = 0 ∧
      financingThrough wealthRuleChannel 5 = 0 ∧
      HasTitle canonicalControlArrangement registry ∧
      ¬ EffectiveControl canonicalControlArrangement
          registry ∧
      EffectiveControl canonicalControlArrangement bank ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity true = 0 ∧
      Converts materialFinancialChannel := by
  refine ⟨?_, ?_, rfl,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.2.1,
    witness_1975.2.1,
    powerConversionRelation2001_PARTIAL.1⟩
  · rw [financing_of_converts _ _ (by decide)]
    exact witness_1971.1
  · rw [financing_of_converts _ _ (by decide)]
    exact witness_1971.2.1

/-- Witness (Test A): the canonical enterprise financed --
need 5 approved through the channel, output 2 supplied, title
with the registry throughout. -/
theorem witness_2002 :
    financingThrough materialFinancialChannel 5 = 5 ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity false = 2 ∧
      HasTitle canonicalControlArrangement registry ∧
      channelGain materialFinancialChannel = 4 :=
  ⟨materialToFinancialPower2002_PARTIAL.1, witness_1975.1,
    materialToFinancialPower2002_PARTIAL.2.2.2.1,
    witness_2001.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop the
no-alternative condition and withholding no longer blocks
output (Stage 1975); block the channel and the same need
finances 0; exceed the credit limit and approval is 0 even
through a converting channel. Asset control alone is not
financing influence. -/
theorem material_financial_drop_NEGATIVE :
    outputUnderConversion
          { bankFinancingConversion with
            noAlternative := false }
          machineryCapacity true = 2 ∧
      financingThrough { materialFinancialChannel with
          unblocked := false } 5 = 0 ∧
      financingThrough materialFinancialChannel 6 = 0 ∧
      ¬ EffectiveControl canonicalControlArrangement
          registry :=
  ⟨conversion_condition_dropped_NEGATIVE.2.1, rfl,
    materialToFinancialPower2002_PARTIAL.2.1,
    materialToFinancialPower2002_PARTIAL.2.2.2.2.1⟩

/-- Hollow audit (Test D): financing is not the asset or the
need renamed. Same need 5, same terms: 5 through the
converting channel, 0 through the blocked channel and 0 with
operativity dropped; only the channel conditions flip it. -/
theorem financing_not_asset_hollow :
    financingThrough materialFinancialChannel 5 = 5 ∧
      financingThrough wealthRuleChannel 5 = 0 ∧
      financingThrough { materialFinancialChannel with
          operative := false } 5 = 0 ∧
      wealthRuleChannel.amount >
        materialFinancialChannel.amount :=
  ⟨materialToFinancialPower2002_PARTIAL.1,
    materialToFinancialPower2002_PARTIAL.2.2.1, rfl,
    powerConversionRelation2001_PARTIAL.2.2.2.2.2.2.1⟩

end PowerConversion

#print axioms PowerConversion.financing_of_converts
#print axioms PowerConversion.materialToFinancialPower2002_PARTIAL
#print axioms PowerConversion.witness_2002
#print axioms PowerConversion.material_financial_drop_NEGATIVE
#print axioms PowerConversion.financing_not_asset_hollow
