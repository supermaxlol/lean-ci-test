/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CollectiveBargainingAndWorkerPower2025

/-!
# Competition and interoperability power (Stage 2026, Wave IX)

Plan: competition, alternative providers and access to
infrastructure. A single provider is a chokepoint however
efficient; competition here means at least two providers plus
interoperability under a shared standard (Stage 1850), so a user
can actually switch. L8 seven questions answered for the
intervention (alternative providers + open standard) in
`competitionAudit`; Q4/Q6 negatives show control shifting to a
standard-setter and a capturable standard.

Overlap audit (exact): reuses Stage 1850 `InteroperableUnder`,
`standardV1`, `canonical_interoperability`,
`unshared_standard_NEGATIVE`, `interoperable_symm`; Stage 1831
alternative gate paths and Stage 1834 critical gates are the
network form of the same redundancy, bridged in the overlap
audit, not re-derived; Stage 1851 gatekeeper concentration
(gamma) is the measure this stage does not duplicate.
`ProviderAccess` is new: no prior provider-count type exists.
Part V: gates, standard and institutions are the shared objects.

**Status: PARTIAL (conditional).** Provider-count/interoperability
arithmetic in-model; entry costs, switching costs, network
effects and real market structure OPEN. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace CountervailingPower

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerArchitecture

/-- Access through a set of providers, with the institutions
whose infrastructure is interoperable for switching. -/
structure ProviderAccess where
  providers : List Institution
  interoperable : List Institution
  deriving DecidableEq, Repr

/-- Effective competition: at least two providers and at least
one interoperable route -- alternatives that cannot be switched
to are nominal. -/
def EffectiveCompetition (p : ProviderAccess) : Prop :=
  2 ≤ p.providers.length ∧ 1 ≤ p.interoperable.length

instance (p : ProviderAccess) :
    Decidable (EffectiveCompetition p) :=
  inferInstanceAs (Decidable (2 ≤ p.providers.length ∧
    1 ≤ p.interoperable.length))

/-- Canonical: bank and registry as alternative providers,
registry interoperable. -/
def canonicalProviders : ProviderAccess :=
  ⟨[bank, registry], [registry]⟩

/-- L8 audit: constrains infrastructural power, bank loses
sole-provider control, registry route gains, no shift, no new
bottleneck, standard capturable in principle, challengeable. -/
def competitionAudit : InterventionAudit :=
  ⟨PowerDomain.infrastructural, bank, registry,
    true, none, false, true, true⟩

/-- Adding a provider preserves effective competition, generally. -/
theorem effectiveCompetition_mono_provider
    (p : ProviderAccess) (i : Institution)
    (h : EffectiveCompetition p) :
    EffectiveCompetition ⟨i :: p.providers, p.interoperable⟩ := by
  refine ⟨?_, h.2⟩
  have hlen := h.1
  simp only [List.length_cons]
  omega

/-- Headline (PARTIAL as a stage, proved in-model): effective
competition, gates interoperable under the shared standard
(1850, symmetric), L8 audit passes, bargaining leg composed. -/
theorem competitionAndInteroperabilityPower2026_canonical_check_PARTIAL :
    EffectiveCompetition canonicalProviders ∧
      InteroperableUnder standardV1 recognitionGateSpec
        financingGateSpec ∧
      InteroperableUnder standardV1 financingGateSpec
        recognitionGateSpec ∧
      L8AuditPasses competitionAudit ∧
      EffectiveBargaining canonicalBargaining :=
  ⟨by decide, canonical_interoperability.1,
    interoperable_symm standardV1 recognitionGateSpec
      financingGateSpec canonical_interoperability.1,
    by decide,
    collectiveBargainingAndWorkerPower2025_canonical_check_PARTIAL.1⟩

/-- Witness (Test A): headline applied -- two named providers,
recognised claim still approved through the interoperable
route, audit domain infrastructural. -/
theorem witness_2026 :
    bank ∈ canonicalProviders.providers ∧
      registry ∈ canonicalProviders.providers ∧
      EffectiveCompetition canonicalProviders ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      competitionAudit.constrained = PowerDomain.infrastructural :=
  ⟨by decide, by decide,
    competitionAndInteroperabilityPower2026_canonical_check_PARTIAL.1,
    witness_1817.1, rfl⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop the second
provider and the chokepoint returns; drop interoperability and
alternatives are nominal; drop the shared standard and gates
are not interoperable (1850); control shifted to the standard
setter fails the L8 audit -- competition policy can relocate,
not remove, concentration. -/
theorem competition_leg_drop_NEGATIVE :
    ¬ EffectiveCompetition ⟨[bank], [registry]⟩ ∧
      ¬ EffectiveCompetition ⟨[bank, registry], []⟩ ∧
      ¬ InteroperableUnder standardV1 recognitionGateSpecV2
          financingGateSpec ∧
      ¬ L8AuditPasses ⟨PowerDomain.infrastructural, bank,
          registry, true, some registry, false, true, true⟩ :=
  ⟨by decide, by decide, unshared_standard_NEGATIVE.2.1,
    by decide⟩

/-- Hollow audit (Test D): competition is no supplied field --
provider list and interoperability list each flip it alone. -/
theorem competition_not_supplied_hollow :
    EffectiveCompetition canonicalProviders ∧
      ¬ EffectiveCompetition ⟨[bank], [registry]⟩ ∧
      ¬ EffectiveCompetition ⟨[bank, registry], []⟩ :=
  ⟨competitionAndInteroperabilityPower2026_canonical_check_PARTIAL.1,
    competition_leg_drop_NEGATIVE.1,
    competition_leg_drop_NEGATIVE.2.1⟩

end CountervailingPower

/-- General headline (Stage 2026, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `competitionAndInteroperabilityPower2026_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem competitionAndInteroperabilityPower2026_PARTIAL
    (p : ProviderAccess) (i : Institution) (h : EffectiveCompetition p) :
    EffectiveCompetition ⟨i :: p.providers, p.interoperable⟩ :=
  effectiveCompetition_mono_provider p i h

#print axioms CountervailingPower.effectiveCompetition_mono_provider
#print axioms CountervailingPower.competitionAndInteroperabilityPower2026_canonical_check_PARTIAL
#print axioms CountervailingPower.competitionAndInteroperabilityPower2026_PARTIAL
#print axioms CountervailingPower.witness_2026
#print axioms CountervailingPower.competition_leg_drop_NEGATIVE
#print axioms CountervailingPower.competition_not_supplied_hollow
