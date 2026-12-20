/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DelegatedAndJurisdictionalAuthority1989

/-!
# Authority separation (Stage 1990, Wave IV)

Plan: separate observation, verification, recognition,
authorization, enforcement, audit, appeal and amendment. The
Stage 1845 matrix already separates these eight plus recording
(nine powers), and Stage 1846 proved nominal separation does not
imply effective separation under a common controller. This stage
proves the Wave IV theorem target in its stated form:

**Formal separation of institutional functions does not guarantee
effective independence** -- two nominally separate organisations
may depend on the same funder, appointing authority or information
provider.

Substantive independence therefore requires, beyond Stage 1839
`IndependentOf` (distinct institutions, distinct controllers),
distinct funder, distinct appointer and distinct information
provider. Each shared channel alone breaks it, with formal
separation and controller independence unchanged -- the channels
are not reducible to the controller relation of 1839/1846.

Overlap audit (exact): Stage 1845 `Controls`, `canonicalMatrix`,
nine `Power` constructors (plan's eight plus recording, bridged
in the witness); Stage 1846 `NominallySeparatedMatrix`,
`EffectivelySeparated`, `canonical_separation`,
`nominal_not_effective_NEGATIVE`; Stage 1839 `Governance`,
`IndependentOf`, `canonicalGovernance`, `capturedGovernance`.
`DependenceChannels` is the only new structure. Part VII
negative: a separated institution can still be captured, here
through funding/appointment/information rather than control.

**Status: PARTIAL (conditional).** Separation and its failure
modes proved in-model over supplied dependence channels; measuring
real funding/appointment/information dependence is OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalPower

open InstitutionalAccessControl

/-- Dependence channels: for each institution, its funder, its
appointing authority and its information provider. Distinct from
the Stage 1839 ultimate controller. -/
structure DependenceChannels where
  funder : Institution → Institution
  appointer : Institution → Institution
  infoProvider : Institution → Institution

/-- Self-dependence: each institution funds, appoints and informs
itself -- the substantively independent baseline. -/
def selfDependence : DependenceChannels where
  funder i := i
  appointer i := i
  infoProvider i := i

/-- Common dependence: every institution shares one funder,
appointer and information provider, institution 9, while keeping
distinct identities and (under canonical governance) distinct
controllers. -/
def commonDependence : DependenceChannels where
  funder _i := ⟨9⟩
  appointer _i := ⟨9⟩
  infoProvider _i := ⟨9⟩

/-- Shared-funder-only dependence: appointment and information
remain self-supplied. -/
def sharedFunderDependence : DependenceChannels where
  funder _i := ⟨9⟩
  appointer i := i
  infoProvider i := i

/-- Shared-appointer-only dependence. -/
def sharedAppointerDependence : DependenceChannels where
  funder i := i
  appointer _i := ⟨9⟩
  infoProvider i := i

/-- Shared-information-provider-only dependence. -/
def sharedInfoDependence : DependenceChannels where
  funder i := i
  appointer i := i
  infoProvider _i := ⟨9⟩

/-- Formal separation: the Stage 1846 nominal separation of the
matrix, named for the plan's theorem target. Bridge, not a
second separation predicate. -/
def FormallySeparated (m : AuthorityMatrix) : Prop :=
  NominallySeparatedMatrix m

/-- Substantive independence of two institutions: Stage 1839
independence plus distinct funder, appointer and information
provider. -/
def SubstantivelyIndependent (dep : DependenceChannels)
    (gov : Governance) (i j : Institution) : Prop :=
  IndependentOf gov i j ∧
    dep.funder i ≠ dep.funder j ∧
    dep.appointer i ≠ dep.appointer j ∧
    dep.infoProvider i ≠ dep.infoProvider j

/-- Substantive independence implies nominal separation of the
pair, generally. -/
theorem substantive_imp_nominal {dep : DependenceChannels}
    {gov : Governance} {i j : Institution}
    (h : SubstantivelyIndependent dep gov i j) :
    NominallySeparated i j :=
  h.1.1

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
matrix is formally and effectively separated, and under
self-dependence the verifier/registry and auditor/bank pairs are
substantively independent. -/
theorem authoritySeparation1990_PARTIAL :
    FormallySeparated canonicalMatrix ∧
      EffectivelySeparated canonicalGovernance canonicalMatrix ∧
      SubstantivelyIndependent selfDependence canonicalGovernance
        verifierInst registry ∧
      SubstantivelyIndependent selfDependence canonicalGovernance
        auditorInst bank :=
  ⟨canonical_separation.1, canonical_separation.2,
    ⟨canonical_reviewer_independent, by decide, by decide,
      by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide,
      by decide, by decide⟩⟩

/-- Witness (Test A): the plan's eight functions each held on the
common path -- observation, verification, recognition,
authorization, enforcement, audit, appeal, amendment -- with the
ninth matrix power, recording, bridged explicitly. -/
theorem witness_1990 :
    Controls canonicalMatrix registry Power.observation ∧
      Controls canonicalMatrix verifierInst Power.verification ∧
      Controls canonicalMatrix registry Power.recognition ∧
      Controls canonicalMatrix bank Power.authorization ∧
      Controls canonicalMatrix bank Power.enforcement ∧
      Controls canonicalMatrix auditorInst Power.audit ∧
      Controls canonicalMatrix verifierInst Power.appeal ∧
      Controls canonicalMatrix ruleAuthority Power.amendment ∧
      Controls canonicalMatrix registry Power.recording ∧
      FormallySeparated canonicalMatrix := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    canonical_separation.1⟩

/-- NEGATIVE (Test B, theorem target; dropped hypothesis:
substantive independence of channels). Formal separation and
controller independence both hold, yet shared funder, shared
appointer and shared information provider -- jointly and each
alone -- destroy substantive independence. Formal separation
does not guarantee effective independence. -/
theorem formal_not_substantive_NEGATIVE :
    FormallySeparated canonicalMatrix ∧
      IndependentOf canonicalGovernance verifierInst registry ∧
      ¬ SubstantivelyIndependent commonDependence
          canonicalGovernance verifierInst registry ∧
      ¬ SubstantivelyIndependent sharedFunderDependence
          canonicalGovernance verifierInst registry ∧
      ¬ SubstantivelyIndependent sharedAppointerDependence
          canonicalGovernance verifierInst registry ∧
      ¬ SubstantivelyIndependent sharedInfoDependence
          canonicalGovernance verifierInst registry ∧
      commonDependence.funder verifierInst =
        commonDependence.funder registry ∧
      commonDependence.appointer verifierInst =
        commonDependence.appointer registry ∧
      commonDependence.infoProvider verifierInst =
        commonDependence.infoProvider registry := by
  refine ⟨canonical_separation.1, canonical_reviewer_independent,
    ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro h
    exact h.2.1 rfl
  · intro h
    exact h.2.1 rfl
  · intro h
    exact h.2.2.1 rfl
  · intro h
    exact h.2.2.2 rfl

/-- Hollow audit (Test D): substantive independence is not a field
of the institutions, matrix or governance. The same pair under
the same governance and formally separated matrix flips with the
dependence channels alone; captured governance (1839/1846) is a
second, distinct failure route. -/
theorem separation_not_supplied_hollow :
    SubstantivelyIndependent selfDependence canonicalGovernance
        verifierInst registry ∧
      ¬ SubstantivelyIndependent commonDependence
          canonicalGovernance verifierInst registry ∧
      FormallySeparated canonicalMatrix ∧
      ¬ EffectivelySeparated capturedGovernance canonicalMatrix :=
  ⟨authoritySeparation1990_PARTIAL.2.2.1,
    formal_not_substantive_NEGATIVE.2.2.1,
    canonical_separation.1, nominal_not_effective_NEGATIVE.2.1⟩

end InstitutionalPower

#print axioms InstitutionalPower.substantive_imp_nominal
#print axioms InstitutionalPower.authoritySeparation1990_PARTIAL
#print axioms InstitutionalPower.witness_1990
#print axioms InstitutionalPower.formal_not_substantive_NEGATIVE
#print axioms InstitutionalPower.separation_not_supplied_hollow
