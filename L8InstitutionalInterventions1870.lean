/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RuleWritingInfluence1869

/-!
# L8 institutional interventions (Stage 1870)

Plan objective (Phase I): define interventions targeting the
conversion of wealth into institutional influence. The plan's
discipline governs this stage: L8 is not assumed to work merely
because its interventions are present; effects are derived inside
the specified system and compared against alternatives.

Three alternatives are compared on the same conversion leg
(Stage 1865 wealth-to-infrastructure conversion feeding Stage
1869 influence weight): no intervention, a cap on conversion
spend, and disclosure of conversion spend. The derived effects
differ in kind. A binding cap bounds the weight gain by the cap
exactly, and tighter caps never give larger weight. Disclosure
records the spend and changes no weight at all: in this system
disclosure alone does not reduce influence, whatever it may do
through channels not modelled here. A non-binding cap (cap at or
above the spend) is exactly no intervention. And a cap on new
conversion does not reduce weight already accumulated: the
registry's information-driven weight 16 is untouched by capping
the bank's conversion. Intervention presence, intervention
bindingness and intervention effect are three separate facts.

Overlap audit (exact): Stage 1869 `ruleWritingWeight` /
`convert_raises_weight` / `weight_wealth_invariant`, Stage 1865
`convertWealthToInfra` / `bankResources` / `registryResources`,
Stage 1868 `ruleInfluence` composed in proof terms. No earlier
L8 module exists in the repo formal tree (searched 2026-12-19 for
the L8 designation; zero files), so `L8Intervention` is a new
object, not a reuse or rename. Earlier repo governance results
(`GovernanceFeedbackAndAmendment.capped_decisive_amendment`,
amendment decisiveness under a cap in a voting menu;
`ClaimConversionPower.productive_not_institutional_NEGATIVE`, P9
power levels) concern different mechanisms -- voting decisiveness
and supplied power levels, not a cap on wealth-to-infrastructure
conversion -- and are bridged by subject only, not imported or
identified. Superseded index draft `InfluenceConcentration1870`
(batch1869-1876): 0 keep as-is.

**Status: PARTIAL.** Interventions act on the stipulated
conversion leg only; enforcement cost, evasion, substitution into
other influence channels and any real L8 design are not modelled.
Disclosure's null effect is a statement about this system, not
about disclosure in general. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- L8 interventions on the wealth-to-influence conversion leg:
none, a cap on conversion spend, or disclosure of conversion
spend. The three alternatives the plan requires comparing rather
than assuming. -/
inductive L8Intervention where
  | none
  | conversionCap (cap : Nat)
  | disclosure
  deriving DecidableEq, Repr

/-- Conversion spend actually permitted under an intervention:
the cap binds spend down to the cap; disclosure permits the full
spend and records it instead. -/
def permittedSpend (u : L8Intervention) (spend : Nat) : Nat :=
  match u with
  | L8Intervention.none => spend
  | L8Intervention.conversionCap cap => min spend cap
  | L8Intervention.disclosure => spend

/-- Spend recorded under an intervention: disclosure creates the
record; no intervention and a bare cap record nothing here. -/
def recordedSpend (u : L8Intervention) (spend : Nat) : Nat :=
  match u with
  | L8Intervention.disclosure => spend
  | _ => 0

/-- Influence weight after conversion under an intervention: the
Stage 1865 conversion at the permitted spend, weighed by Stage
1869. This is the quantity whose movement is derived, never
assumed. -/
def intervenedWeight (r : ControlResources) (spend : Nat)
    (u : L8Intervention) : Nat :=
  ruleWritingWeight
    (convertWealthToInfra r (permittedSpend u spend))

/-- Derived effect of a cap: when the permitted spend is
affordable, the weight gain over the starting profile is exactly
the permitted spend, hence at most the cap. The bound is the
conversion theorem of Stage 1869 applied at the capped spend. -/
theorem cap_bounds_gain (r : ControlResources) (spend cap : Nat)
    (h : min spend cap ≤ r.wealth) :
    intervenedWeight r spend (L8Intervention.conversionCap cap) =
        ruleWritingWeight r + min spend cap ∧
      intervenedWeight r spend (L8Intervention.conversionCap cap) ≤
        ruleWritingWeight r + cap := by
  have hgain := convert_raises_weight r (min spend cap) h
  constructor
  · exact hgain
  · show ruleWritingWeight
        (convertWealthToInfra r (min spend cap)) ≤
      ruleWritingWeight r + cap
    rw [hgain]
    have hmin : min spend cap ≤ cap := Nat.min_le_right spend cap
    omega

/-- Tighter caps never give larger weight: cap comparison is
monotone in the cap, derived from the exact gain formula. -/
theorem cap_monotone (r : ControlResources) (spend cap₁ cap₂ : Nat)
    (h₁ : min spend cap₁ ≤ r.wealth)
    (h₂ : min spend cap₂ ≤ r.wealth) (hle : cap₁ ≤ cap₂) :
    intervenedWeight r spend (L8Intervention.conversionCap cap₁) ≤
      intervenedWeight r spend
        (L8Intervention.conversionCap cap₂) := by
  rw [(cap_bounds_gain r spend cap₁ h₁).1,
    (cap_bounds_gain r spend cap₂ h₂).1]
  have hmin : min spend cap₁ ≤ min spend cap₂ := by omega
  omega

/-- Derived effect of disclosure: weight identical to no
intervention, record different. Disclosure alone does not reduce
influence in this system; any effect must travel through a
channel this stage does not model, and none is claimed. -/
theorem disclosure_no_weight_effect (r : ControlResources)
    (spend : Nat) :
    intervenedWeight r spend L8Intervention.disclosure =
        intervenedWeight r spend L8Intervention.none ∧
      recordedSpend L8Intervention.disclosure spend = spend ∧
      recordedSpend L8Intervention.none spend = 0 := by
  refine ⟨rfl, rfl, rfl⟩

/-- Headline (PARTIAL as a stage, proved in-model): alternatives
compared on the bank's conversion of 10 wealth on the common
path. No intervention gives weight 25; a cap of 2 gives 17, a
strict reduction derived from the gain bound; disclosure gives
25 with a record of 10. The cap does not abolish participation
(17 is positive), does not move formal amendment power (Stage
1868), and does not touch the registry's accumulated weight 16:
the intervention targets one conversion leg, and its derived
effect is exactly that leg's bound, no more. -/
theorem l8InstitutionalInterventions1870_PARTIAL :
    intervenedWeight bankResources 10 L8Intervention.none = 25 ∧
      intervenedWeight bankResources 10
          (L8Intervention.conversionCap 2) = 17 ∧
      intervenedWeight bankResources 10
          (L8Intervention.conversionCap 2) <
        intervenedWeight bankResources 10 L8Intervention.none ∧
      intervenedWeight bankResources 10
          L8Intervention.disclosure = 25 ∧
      recordedSpend L8Intervention.disclosure 10 = 10 ∧
      0 < intervenedWeight bankResources 10
          (L8Intervention.conversionCap 2) ∧
      ruleWritingWeight registryResources = 16 ∧
      ruleInfluence bank = 0 ∧
      ruleInfluence ruleAuthority = 1 := by
  refine ⟨by decide, by decide, by decide,
    (disclosure_no_weight_effect bankResources 10).1.trans
      (by decide), rfl, by decide,
    ruleWritingInfluence1869_PARTIAL.2.1,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ruleWritingInfluence1869_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Witness (Test A): the gain bound and monotonicity applied --
cap 2 on spend 10 gains exactly 2 over the bank's weight 15, and
cap 2 never exceeds cap 5 on the same conversion. -/
theorem witness_1870 :
    intervenedWeight bankResources 10
        (L8Intervention.conversionCap 2) =
      ruleWritingWeight bankResources + 2 ∧
    intervenedWeight bankResources 10
        (L8Intervention.conversionCap 2) ≤
      intervenedWeight bankResources 10
        (L8Intervention.conversionCap 5) ∧
    intervenedWeight bankResources 10
        (L8Intervention.conversionCap 5) = 20 := by
  refine ⟨?_, cap_monotone bankResources 10 2 5 (by decide)
    (by decide) (by decide), by decide⟩
  have h := (cap_bounds_gain bankResources 10 2 (by decide)).1
  simpa using h

/-- NEGATIVE (Test B, dropped hypothesis: bindingness). A cap at
or above the spend is exactly no intervention, and a cap on new
conversion leaves already-accumulated weight standing: capping
the bank at 0 freezes its weight at 15 while the registry's 16,
built from information stock, is unchanged, and disclosure's
record coexists with the full uncapped weight 25. Presence of an
intervention is not an effect. -/
theorem nonbinding_cap_no_effect_NEGATIVE :
    intervenedWeight bankResources 4
        (L8Intervention.conversionCap 10) =
      intervenedWeight bankResources 4 L8Intervention.none ∧
    intervenedWeight bankResources 10
        (L8Intervention.conversionCap 0) =
      ruleWritingWeight bankResources ∧
    ruleWritingWeight registryResources = 16 ∧
    intervenedWeight bankResources 10 L8Intervention.disclosure =
      25 ∧
    recordedSpend L8Intervention.disclosure 10 = 10 := by
  refine ⟨by decide, by decide,
    ruleWritingInfluence1869_PARTIAL.2.1, by decide, rfl⟩

-- Hollow audit (Test D): the intervention label is not the
-- effect. Cap 10 and no intervention give one weight on spend 4;
-- disclosure and no intervention give one weight on spend 10
-- while their records differ; cap 2 and cap 5 give different
-- weights under one label family. Only the permitted-spend
-- arithmetic, not the constructor, moves the outcome.
theorem intervention_label_not_effect_hollow :
    intervenedWeight bankResources 4
        (L8Intervention.conversionCap 10) =
      intervenedWeight bankResources 4 L8Intervention.none ∧
    intervenedWeight bankResources 10 L8Intervention.disclosure =
      intervenedWeight bankResources 10 L8Intervention.none ∧
    recordedSpend L8Intervention.disclosure 10 ≠
      recordedSpend L8Intervention.none 10 ∧
    intervenedWeight bankResources 10
        (L8Intervention.conversionCap 2) ≠
      intervenedWeight bankResources 10
        (L8Intervention.conversionCap 5) := by
  refine ⟨by decide,
    (disclosure_no_weight_effect bankResources 10).1, by decide,
    by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.cap_bounds_gain
#print axioms InstitutionalAccessControl.cap_monotone
#print axioms InstitutionalAccessControl.disclosure_no_weight_effect
#print axioms InstitutionalAccessControl.l8InstitutionalInterventions1870_PARTIAL
#print axioms InstitutionalAccessControl.witness_1870
#print axioms InstitutionalAccessControl.nonbinding_cap_no_effect_NEGATIVE
#print axioms InstitutionalAccessControl.intervention_label_not_effect_hollow
