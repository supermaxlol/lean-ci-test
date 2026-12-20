/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalToEconomicPower2006

/-!
# Cross-domain power feedback (Stage 2007, Wave VI)

Plan: represent recursive feedback across material, epistemic
and political domains. The central conversion model is
`P_{t+1} = Phi(P_t, X_t, R_t, U_t, eps_t)`, where `P` is a
multidimensional profile over the 16 domains, `X` the economic
and institutional state, `R` the rule structure, `U` actions
and interventions, and `eps` disturbances. Critical constraint,
stated as structure here: the 16 domains are not added into a
single number called total power. Profiles are compared by the
componentwise partial order only; cross-domain dominance
requires at-least-as-much in every coordinate and strictly
more somewhere (plan Part III.5). A coordinate sum is defined
solely for the translation-loss NEGATIVE showing two
incomparable profiles with equal sums: aggregation destroys
exactly the order information the profile carries, so no
total-power score is defined or used anywhere in this wave.

`Phi` here moves four coordinates through named channels --
investment `U` into the productive coordinate, state `X` into
the classificatory coordinate, rule change `R` into the
constitutional coordinate, disturbance `eps` out of the
financial coordinate -- and leaves the other twelve standing,
so some forms of power increase while others decrease in one
transition, as the plan requires (competition policy and
privacy reform examples). Feedback is iteration of `Phi`:
this period's converted profile is next period's source
profile. The recursive loop resources to capabilities to
influence to rule changes to resource distribution (plan Part
III.6) is represented, with counterexamples: zero investment
converts nothing, and a disturbance can reverse a financial
gain while institutional coordinates still rise.

Overlap audit (exact): coordinates are the Stage 1963 sixteen
domains in plan order; canonical profile values are bridged
from Stage 1869 weights and Stage 2001-2006 gains by subject,
not identified with them. Profile bridge (rewire 7.5, done):
Stage 1968 `DomainProfile` / `Dominates` is in the import cone
through Stage 2001 and `PowerProfile16` is bridged to it below
by the support projection, with a translation-loss audit: the
support keeps which domains are present and loses every
coordinate magnitude, and the indicator profile back loses the
same magnitudes in reverse. The two `bankProfile` definitions
-- Stage 1968 `PowerArchitecture.bankProfile` (domain list)
and this stage's `PowerConversion.bankProfile` (coordinates)
-- are bridged explicitly below, not renamed and not
identified. No total-power score is introduced by the bridge.
No earlier compiled module defines a 16-coordinate profile or
a transition of this form.

**Status: PARTIAL (conditional).** Transition, partial order
and feedback proved in-model over stipulated coordinates;
measurement units per domain, real transition magnitudes and
any aggregation weights are OPEN -- deliberately, per the
plan's critical constraint. Counts 0/2/10 unchanged. No repo
edit, push, merge, CI or publish.
-/

namespace PowerConversion

open InstitutionalAccessControl MaterialPower EpistemicPower
  InstitutionalPower PowerArchitecture SocialTemporalPower

/-- Power profile over the 16 domains in plan order (Part
I.3): a conceptual profile, not a numerical score. Coordinates
are stipulated indices; incomparable scales are exactly why
comparison is partial-order only. -/
structure PowerProfile16 where
  productive : Nat
  ownership : Nat
  financial : Nat
  infrastructural : Nat
  observational : Nat
  epistemic : Nat
  classificatory : Nat
  verification : Nat
  legalContractual : Nat
  constitutionalRulemaking : Nat
  enforcementCoercion : Nat
  organisationalCoordination : Nat
  agendaAttention : Nat
  culturalNormative : Nat
  biopoliticalPopulation : Nat
  temporalOptionSetting : Nat
  deriving DecidableEq, Repr

/-- Componentwise partial order on profiles: at least as much
in every one of the 16 coordinates. No total order and no
scalar aggregation is defined. -/
def ProfileLe (p q : PowerProfile16) : Prop :=
  p.productive ≤ q.productive ∧ p.ownership ≤ q.ownership ∧
    p.financial ≤ q.financial ∧
    p.infrastructural ≤ q.infrastructural ∧
    p.observational ≤ q.observational ∧
    p.epistemic ≤ q.epistemic ∧
    p.classificatory ≤ q.classificatory ∧
    p.verification ≤ q.verification ∧
    p.legalContractual ≤ q.legalContractual ∧
    p.constitutionalRulemaking ≤ q.constitutionalRulemaking ∧
    p.enforcementCoercion ≤ q.enforcementCoercion ∧
    p.organisationalCoordination ≤
      q.organisationalCoordination ∧
    p.agendaAttention ≤ q.agendaAttention ∧
    p.culturalNormative ≤ q.culturalNormative ∧
    p.biopoliticalPopulation ≤ q.biopoliticalPopulation ∧
    p.temporalOptionSetting ≤ q.temporalOptionSetting

instance (p q : PowerProfile16) : Decidable (ProfileLe p q) := by
  unfold ProfileLe
  infer_instance

/-- Cross-domain dominance (plan Part III.5): at least as much
everywhere and not dominated back, i.e. strictly more in at
least one comparable coordinate. -/
def ProfileDominates (p q : PowerProfile16) : Prop :=
  ProfileLe q p ∧ ¬ ProfileLe p q

instance (p q : PowerProfile16) :
    Decidable (ProfileDominates p q) := by
  unfold ProfileDominates
  infer_instance

/-- Coordinate sum, defined ONLY for the translation-loss
NEGATIVE below. It is not a total-power score, is used in no
headline, and the NEGATIVE shows why: equal sums, incomparable
profiles. -/
def coordinateSumForLossAudit (p : PowerProfile16) : Nat :=
  p.productive + p.ownership + p.financial +
    p.infrastructural + p.observational + p.epistemic +
    p.classificatory + p.verification + p.legalContractual +
    p.constitutionalRulemaking + p.enforcementCoercion +
    p.organisationalCoordination + p.agendaAttention +
    p.culturalNormative + p.biopoliticalPopulation +
    p.temporalOptionSetting

/-- The conversion transition `Phi(P, X, R, U, eps)`:
investment `U` raises the productive coordinate, state `X`
raises the classificatory coordinate, rule change `R` raises
the constitutional coordinate, disturbance `eps` lowers the
financial coordinate; the other twelve coordinates stand.
Some forms increase while another decreases, in one step. -/
def Phi (p : PowerProfile16) (x r u eps : Nat) :
    PowerProfile16 where
  productive := p.productive + u
  ownership := p.ownership
  financial := p.financial - eps
  infrastructural := p.infrastructural
  observational := p.observational
  epistemic := p.epistemic
  classificatory := p.classificatory + x
  verification := p.verification
  legalContractual := p.legalContractual
  constitutionalRulemaking := p.constitutionalRulemaking + r
  enforcementCoercion := p.enforcementCoercion
  organisationalCoordination := p.organisationalCoordination
  agendaAttention := p.agendaAttention
  culturalNormative := p.culturalNormative
  biopoliticalPopulation := p.biopoliticalPopulation
  temporalOptionSetting := p.temporalOptionSetting

/-- Canonical bank profile: financial and classificatory
coordinates high, constitutional coordinate zero -- the bank
converts through gates, not rule-making (Stages 2001/2003). -/
def bankProfile : PowerProfile16 :=
  ⟨4, 6, 10, 5, 3, 4, 8, 2, 5, 0, 3, 4, 6, 2, 1, 7⟩

/-- Canonical registry profile: verification and legal
coordinates high, financial coordinate low. Incomparable with
the bank profile: neither dominates. -/
def registryProfile : PowerProfile16 :=
  ⟨2, 3, 2, 4, 6, 7, 5, 9, 8, 1, 2, 5, 3, 4, 5, 3⟩

/-- General theorem: the productive coordinate after `Phi` is
exactly the old coordinate plus investment; zero investment
converts nothing in that coordinate. -/
theorem phi_productive (p : PowerProfile16)
    (x r u eps : Nat) :
    (Phi p x r u eps).productive = p.productive + u := rfl

/-- General theorem: untouched coordinates stand under `Phi`;
feedback moves only the named channels. -/
theorem phi_ownership_stands (p : PowerProfile16)
    (x r u eps : Nat) :
    (Phi p x r u eps).ownership = p.ownership := rfl

/-- General theorem: partial order is reflexive on profiles. -/
theorem profileLe_refl (p : PowerProfile16) :
    ProfileLe p p := by
  unfold ProfileLe
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _⟩

/-- Headline (PARTIAL as a stage, proved in-model): one `Phi`
step on the bank profile with state 2, rule change 1,
investment 3 and disturbance 4 raises productive 4 to 7,
classificatory 8 to 10 and constitutional 0 to 1 while
financial falls 10 to 6; a second feedback step compounds the
productive coordinate to 10; bank and registry profiles are
incomparable, neither dominating, while each dominates itself
in the partial order's reflexive leg. -/
theorem crossDomainPowerFeedback2007_PARTIAL :
    (Phi bankProfile 2 1 3 4).productive = 7 ∧
      (Phi bankProfile 2 1 3 4).classificatory = 10 ∧
      (Phi bankProfile 2 1 3 4).constitutionalRulemaking =
        1 ∧
      (Phi bankProfile 2 1 3 4).financial = 6 ∧
      (Phi bankProfile 2 1 3 4).financial <
        bankProfile.financial ∧
      (Phi (Phi bankProfile 2 1 3 4) 0 0 3 0).productive =
        10 ∧
      ¬ ProfileLe bankProfile registryProfile ∧
      ¬ ProfileLe registryProfile bankProfile ∧
      ¬ ProfileDominates bankProfile registryProfile ∧
      ¬ ProfileDominates registryProfile bankProfile ∧
      ProfileLe bankProfile bankProfile ∧
      channelGain materialFinancialChannel = 4 ∧
      accessUnderRule ruleV2 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, rfl, by decide,
    by decide, by decide, by decide, profileLe_refl _,
    powerConversionRelation2001_PARTIAL.2.1,
    institutionalToEconomicPower2006_PARTIAL.2.2.2.1⟩

/-- Witness (Test A): feedback applied twice on the canonical
path -- productive coordinate 4, then 7, then 10 under
repeated investment, financial coordinate falling under
disturbance, classification channel still converting. -/
theorem witness_2007 :
    bankProfile.productive = 4 ∧
      (Phi bankProfile 2 1 3 4).productive = 7 ∧
      (Phi (Phi bankProfile 2 1 3 4) 0 0 3 0).productive =
        10 ∧
      (Phi bankProfile 2 1 3 4).financial = 6 ∧
      Converts classificationAccessChannel :=
  ⟨rfl, phi_productive bankProfile 2 1 3 4,
    crossDomainPowerFeedback2007_PARTIAL.2.2.2.2.2.1, rfl,
    powerConversionRelation2001_PARTIAL.2.2.1⟩

/-- NEGATIVE (Test B, dropped inputs named): drop investment
and the productive coordinate stands; drop state and rule
change and those coordinates stand; a disturbance at the full
financial coordinate empties it. Feedback converts only what
its inputs carry -- conversion is not automatic. -/
theorem feedback_input_drop_NEGATIVE :
    (Phi bankProfile 2 1 0 4).productive =
        bankProfile.productive ∧
      (Phi bankProfile 0 0 3 4).classificatory =
        bankProfile.classificatory ∧
      (Phi bankProfile 0 0 3 4).constitutionalRulemaking =
        bankProfile.constitutionalRulemaking ∧
      (Phi bankProfile 0 0 0 10).financial = 0 ∧
      ¬ ProfileDominates bankProfile registryProfile :=
  ⟨rfl, rfl, rfl, rfl,
    crossDomainPowerFeedback2007_PARTIAL.2.2.2.2.2.2.2.2.1⟩

/-- Hollow / translation-loss audit (Test D): aggregation is
not order. Two profiles with equal coordinate sums are
incomparable in the partial order, so any total-power score
built by summing coordinates identifies what the profile
distinguishes; and the same profile under different inputs
reaches different successors, so the successor is not a
supplied field of the profile. -/
theorem profile_not_total_score_hollow :
    coordinateSumForLossAudit
          ⟨10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0⟩ =
        coordinateSumForLossAudit
          ⟨0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0⟩ ∧
      ¬ ProfileLe
          ⟨10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0⟩
          ⟨0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0⟩ ∧
      ¬ ProfileLe
          ⟨0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0⟩
          ⟨10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0⟩ ∧
      Phi bankProfile 2 1 3 4 ≠ Phi bankProfile 0 0 0 0 ∧
      (Phi bankProfile 0 0 0 0).productive =
        bankProfile.productive :=
  ⟨rfl, by decide, by decide, by decide, rfl⟩

/-- Coordinate of a profile at a Wave I domain: the bridge
reading of `PowerProfile16` against `PowerDomain`. -/
def coordinateOf (d : PowerDomain) (p : PowerProfile16) : Nat :=
  match d with
  | PowerDomain.productive => p.productive
  | PowerDomain.ownership => p.ownership
  | PowerDomain.financial => p.financial
  | PowerDomain.infrastructural => p.infrastructural
  | PowerDomain.observational => p.observational
  | PowerDomain.epistemic => p.epistemic
  | PowerDomain.classificatory => p.classificatory
  | PowerDomain.verification => p.verification
  | PowerDomain.legalContractual => p.legalContractual
  | PowerDomain.constitutionalRulemaking =>
      p.constitutionalRulemaking
  | PowerDomain.enforcementCoercion => p.enforcementCoercion
  | PowerDomain.organisationalCoordination =>
      p.organisationalCoordination
  | PowerDomain.agendaAttention => p.agendaAttention
  | PowerDomain.culturalNormative => p.culturalNormative
  | PowerDomain.biopoliticalPopulation =>
      p.biopoliticalPopulation
  | PowerDomain.temporalOptionSetting =>
      p.temporalOptionSetting

/-- Support projection `PowerProfile16 → DomainProfile`
(Stage 1968): domains with positive coordinate. Translation
loss: presence is kept, magnitudes are dropped. -/
def profileSupport (p : PowerProfile16) : DomainProfile :=
  allDomains.filter (fun d => decide (0 < coordinateOf d p))

/-- Indicator profile `DomainProfile → PowerProfile16`:
coordinate 1 on listed domains, 0 elsewhere. Translation
loss in reverse: every magnitude above presence is dropped. -/
def indicatorProfile (q : DomainProfile) : PowerProfile16 where
  productive :=
    if PowerDomain.productive ∈ q then 1 else 0
  ownership := if PowerDomain.ownership ∈ q then 1 else 0
  financial := if PowerDomain.financial ∈ q then 1 else 0
  infrastructural :=
    if PowerDomain.infrastructural ∈ q then 1 else 0
  observational :=
    if PowerDomain.observational ∈ q then 1 else 0
  epistemic := if PowerDomain.epistemic ∈ q then 1 else 0
  classificatory :=
    if PowerDomain.classificatory ∈ q then 1 else 0
  verification :=
    if PowerDomain.verification ∈ q then 1 else 0
  legalContractual :=
    if PowerDomain.legalContractual ∈ q then 1 else 0
  constitutionalRulemaking :=
    if PowerDomain.constitutionalRulemaking ∈ q then 1 else 0
  enforcementCoercion :=
    if PowerDomain.enforcementCoercion ∈ q then 1 else 0
  organisationalCoordination :=
    if PowerDomain.organisationalCoordination ∈ q then 1
    else 0
  agendaAttention :=
    if PowerDomain.agendaAttention ∈ q then 1 else 0
  culturalNormative :=
    if PowerDomain.culturalNormative ∈ q then 1 else 0
  biopoliticalPopulation :=
    if PowerDomain.biopoliticalPopulation ∈ q then 1 else 0
  temporalOptionSetting :=
    if PowerDomain.temporalOptionSetting ∈ q then 1 else 0

/-- General bridge: componentwise profile order implies
support inclusion (Stage 1968 `Dominates`) in the same
direction. The converse fails: see the loss NEGATIVE. -/
theorem profileLe_support_dominates {p q : PowerProfile16}
    (h : ProfileLe p q) :
    Dominates (profileSupport q) (profileSupport p) := by
  intro d hd
  simp only [profileSupport, List.mem_filter,
    decide_eq_true_eq] at hd ⊢
  refine ⟨hd.1, ?_⟩
  have hpos := hd.2
  cases d <;> simp only [coordinateOf] at hpos ⊢ <;>
    unfold ProfileLe at h <;> omega

/-- Bridge witness (Test A): the two bank profiles bridged
explicitly -- the support of this stage's coordinate
`bankProfile` contains every domain of Stage 1968's
`PowerArchitecture.bankProfile`, the constitutional domain
is absent from both readings, and neither 1968 profile
dominates the rule-authority profile. -/
theorem bankProfile_bridge_witness :
    Dominates (profileSupport bankProfile)
        PowerArchitecture.bankProfile ∧
      PowerDomain.constitutionalRulemaking ∉
        profileSupport bankProfile ∧
      PowerDomain.financial ∈ profileSupport bankProfile ∧
      ¬ Dominates PowerArchitecture.bankProfile
          ruleAuthorityProfile ∧
      bankProfile.financial = 10 ∧
      (Phi bankProfile 2 1 3 4).productive = 7 := by
  refine ⟨by decide, by decide, by decide,
    power_taxonomy_capstone1968_PARTIAL.2.2.2.2.1, rfl,
    crossDomainPowerFeedback2007_PARTIAL.1⟩

/-- Bridge NEGATIVE / translation-loss audit (Test B,
dropped hypothesis: coordinate magnitudes). Same model:
lowering the financial coordinate from 10 to 1 leaves the
support unchanged, and support inclusion between registry
and bank profiles holds while componentwise order fails in
both directions -- the `DomainProfile` translation loses
exactly the magnitude information the partial order uses.
No total-power score repairs this; none is defined. -/
theorem profile_support_loss_NEGATIVE :
    profileSupport { bankProfile with financial := 1 } =
        profileSupport bankProfile ∧
      ({ bankProfile with financial := 1 } :
        PowerProfile16).financial ≠ bankProfile.financial ∧
      Dominates (profileSupport registryProfile)
        (profileSupport bankProfile) ∧
      ¬ ProfileLe bankProfile registryProfile ∧
      ¬ ProfileLe registryProfile bankProfile := by
  refine ⟨by decide, by decide, by decide,
    crossDomainPowerFeedback2007_PARTIAL.2.2.2.2.2.2.1,
    crossDomainPowerFeedback2007_PARTIAL.2.2.2.2.2.2.2.1⟩

/-- Bridge hollow audit (Test D): round-tripping through
the support does not return the profile -- the indicator
profile of the bank support has financial coordinate 1, not
10 -- while support of the 1968 bank profile's indicator
recovers exactly its domains under inclusion both ways. -/
theorem profile_bridge_not_supplied_hollow :
    indicatorProfile (profileSupport bankProfile) ≠
        bankProfile ∧
      (indicatorProfile (profileSupport bankProfile)).financial
        = 1 ∧
      Dominates
        (profileSupport
          (indicatorProfile PowerArchitecture.bankProfile))
        PowerArchitecture.bankProfile ∧
      Dominates PowerArchitecture.bankProfile
        (profileSupport
          (indicatorProfile PowerArchitecture.bankProfile)) := by
  decide

end PowerConversion

#print axioms PowerConversion.phi_productive
#print axioms PowerConversion.profileLe_refl
#print axioms PowerConversion.profileLe_support_dominates
#print axioms PowerConversion.bankProfile_bridge_witness
#print axioms PowerConversion.profile_support_loss_NEGATIVE
#print axioms PowerConversion.profile_bridge_not_supplied_hollow
#print axioms PowerConversion.crossDomainPowerFeedback2007_PARTIAL
#print axioms PowerConversion.witness_2007
#print axioms PowerConversion.feedback_input_drop_NEGATIVE
#print axioms PowerConversion.profile_not_total_score_hollow
