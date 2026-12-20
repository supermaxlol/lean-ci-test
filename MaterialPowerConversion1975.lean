/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ControlRightsVsTitle1974

/-!
# Material power conversion (Stage 1975, Wave II)

Plan: define conditions under which resource control
becomes influence over others. Resource possession alone is
not power over another actor (Wave I distinction): control
converts to influence only when the controlled resource is
essential to the dependent, the dependent has no
alternative, the controller can withhold, and the gate is
operative in the dependent's production. Influence is
measured counterfactually, as the output difference
withholding makes against the supplied baseline.

Overlap audit (exact): Stage 1973 `CriticalDependency` /
`outputIfWithheld`, Stage 1972 essential facilities, Stage
1974 `EffectiveControl`, and Stage 1865
`convertWealthToInfra` / `witness_1865` composed. The
Stage 1865 conversion is wealth into infrastructure stock;
this stage's conversion is resource control into influence
over a dependent. They are bridged on the same bank and
path, not identified: spending wealth into stock does not
by itself create a dependent. Cross-domain conversion in
general is Wave VI (2001-2008); this stage states only the
material conditions.

**Status: PARTIAL (conditional).** Conditions are
stipulated booleans on the canonical path; bargaining,
reputation and repeated interaction are OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace MaterialPower

open InstitutionalAccessControl

/-- Conversion conditions: the resource is essential to
the dependent, the dependent has no alternative, the
controller can withhold supply, and the gate is operative
in the dependent's production. Each condition is named so
each can be dropped in the NEGATIVE. -/
structure ConversionConditions where
  essential : Bool
  noAlternative : Bool
  canWithhold : Bool
  gateOperative : Bool
  deriving DecidableEq, Repr

/-- Conversion holds exactly when every condition holds. -/
def ConvertsToInfluence (c : ConversionConditions) : Prop :=
  c.essential = true ∧ c.noAlternative = true ∧
    c.canWithhold = true ∧ c.gateOperative = true

instance (c : ConversionConditions) :
    Decidable (ConvertsToInfluence c) := by
  unfold ConvertsToInfluence
  infer_instance

/-- Output under a conversion situation: production is
blocked exactly when conversion conditions hold and supply
is actually withheld; otherwise feasible output stands. -/
def outputUnderConversion (c : ConversionConditions)
    (cap : ProductiveCapacity) (withheld : Bool) : Nat :=
  if c.essential && c.noAlternative && c.canWithhold &&
        c.gateOperative && withheld then 0
  else maxFeasibleOutput cap

/-- Canonical conversion conditions for the bank over the
registry through financing: essential working capital, no
alternative financier (Stage 1973), withholding possible
under the terms (Stage 1971), operative in production
(Stage 1969). -/
def bankFinancingConversion : ConversionConditions :=
  ⟨true, true, true, true⟩

/-- Conversion conditions for the registry over the bank:
the registry's machinery is not essential to the bank, the
bank has alternatives, and no gate of the registry is
operative in the bank's activity. Ownership of the
productive asset does not convert upward. -/
def registryOverBankConversion : ConversionConditions :=
  ⟨false, false, true, false⟩

/-- General theorem: when conversion conditions hold and
supply is withheld, output is blocked; influence is the
counterfactual difference from feasible output. -/
theorem conversion_withholding_blocks
    (c : ConversionConditions) (cap : ProductiveCapacity)
    (h : ConvertsToInfluence c) :
    outputUnderConversion c cap true = 0 := by
  unfold outputUnderConversion ConvertsToInfluence at *
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2, Bool.and_true,
    ↓reduceIte]

/-- General theorem: without actual withholding, conversion
conditions alone change no output. Latent power is not
exercise (Wave I distinction, composed through Stage 1969's
via the Stage 1968 capstone import). -/
theorem latent_conversion_no_effect
    (c : ConversionConditions) (cap : ProductiveCapacity) :
    outputUnderConversion c cap false =
      maxFeasibleOutput cap := by
  unfold outputUnderConversion
  simp

/-- Headline (PARTIAL as a stage, proved in-model): the
bank's financing control converts to influence over the
registry -- withholding blocks output 2 to 0 -- while the
registry's machinery ownership does not convert to
influence over the bank; and the bank's Stage 1865 wealth
conversion into infrastructure stock is a separate leg on
the same path, raising its stock 5 to 9 without by itself
creating the dependency. -/
theorem materialPowerConversion1975_canonical_check_PARTIAL :
    ConvertsToInfluence bankFinancingConversion ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity true = 0 ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity false = 2 ∧
      ¬ ConvertsToInfluence registryOverBankConversion ∧
      outputUnderConversion registryOverBankConversion
          machineryCapacity true = 2 ∧
      (convertWealthToInfra bankResources 4).infraControl =
        9 ∧
      CriticalDependency financingDependency ∧
      EffectiveControl canonicalControlArrangement bank := by
  refine ⟨by decide,
    conversion_withholding_blocks _ _ (by decide),
    latent_conversion_no_effect _ _, ?_, rfl,
    witness_1865.1, materialDependency1973_canonical_check_PARTIAL.1,
    ownership_not_equivalent_effective_control1974_canonical_check_PARTIAL.2.2.2.1⟩
  intro h
  have hess := h.1
  exact absurd hess (by decide)

/-- Witness (Test A): the counterfactual pair on the
canonical path -- same capacity, same conditions, output
2 supplied and 0 withheld. -/
theorem witness_1975 :
    outputUnderConversion bankFinancingConversion
        machineryCapacity false = 2 ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity true = 0 ∧
      maxFeasibleOutput machineryCapacity = 2 := by
  exact ⟨materialPowerConversion1975_canonical_check_PARTIAL.2.2.1,
    materialPowerConversion1975_canonical_check_PARTIAL.2.1, rfl⟩

/-- NEGATIVE (Test B, each named condition dropped in
turn). Drop essentiality, the no-alternative condition,
withholding capacity, or gate operativity, and withholding
no longer blocks output. Conversion is the conjunction,
not any single condition, and resource control alone --
the registry over the bank -- does not convert. -/
theorem conversion_condition_dropped_NEGATIVE :
    outputUnderConversion
          { bankFinancingConversion with essential := false }
          machineryCapacity true = 2 ∧
      outputUnderConversion
          { bankFinancingConversion with
            noAlternative := false }
          machineryCapacity true = 2 ∧
      outputUnderConversion
          { bankFinancingConversion with
            canWithhold := false }
          machineryCapacity true = 2 ∧
      outputUnderConversion
          { bankFinancingConversion with
            gateOperative := false }
          machineryCapacity true = 2 ∧
      ¬ ConvertsToInfluence registryOverBankConversion := by
  exact ⟨rfl, rfl, rfl, rfl,
    materialPowerConversion1975_canonical_check_PARTIAL.2.2.2.1⟩

/-- Hollow audit (Test D): resource totals are not
influence. The bank's Stage 1865 total exceeds the
registry's, yet influence runs only through the conversion
conditions: with one condition dropped the same wealthy
bank blocks nothing, so no headline conclusion is a stock
or total unfolded. -/
theorem resource_total_not_influence_hollow :
    totalResources bankResources >
        totalResources registryResources ∧
      outputUnderConversion
          { bankFinancingConversion with
            noAlternative := false }
          machineryCapacity true =
        maxFeasibleOutput machineryCapacity ∧
      outputUnderConversion bankFinancingConversion
          machineryCapacity true = 0 := by
  exact ⟨by decide, rfl,
    materialPowerConversion1975_canonical_check_PARTIAL.2.1⟩

/-- General headline (Stage 1975, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `materialPowerConversion1975_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem materialPowerConversion1975_PARTIAL (c : ConversionConditions)
    (cap : ProductiveCapacity) :
    (ConvertsToInfluence c → outputUnderConversion c cap true = 0) ∧
      outputUnderConversion c cap false = maxFeasibleOutput cap :=
  ⟨conversion_withholding_blocks c cap, latent_conversion_no_effect c cap⟩

#print axioms MaterialPower.materialPowerConversion1975_canonical_check_PARTIAL
#print axioms MaterialPower.materialPowerConversion1975_PARTIAL
#print axioms MaterialPower.conversion_condition_dropped_NEGATIVE
#print axioms MaterialPower.witness_1975

end MaterialPower
