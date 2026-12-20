/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PublicInformationAndDataRights2027

/-!
# Independent audit and verification capacity (Stage 2028, Wave IX)

Plan: separate decision-making from validation and auditing.
Substantive independence is Stage 1990's, exactly: Stage 1839
controller independence plus distinct funder, appointer and
information provider. Formal separation alone does not guarantee
it (1990 theorem target). Audit capacity additionally needs
funding inside a budget (ROIE Section 9: accountability consumes
resources, not assumed free; Stage 1871 viability budget leg).
L8 seven questions in `auditAudit`.

Overlap audit (exact): reuses Stage 1990
`SubstantivelyIndependent`, `selfDependence`,
`commonDependence`, `sharedFunderDependence`,
`authoritySeparation1990_PARTIAL`,
`formal_not_substantive_NEGATIVE`, `substantive_imp_nominal`;
Stage 1871 `oversightCapacity`, `captured_oversight_zero_NEGATIVE`;
Stage 1847 independent verification and Stage 1950 independent
audit are bridged, not duplicated. `AuditCapacity` is new only
as the funded conjunction of the 1990 predicate.

**Status: PARTIAL (conditional).** Independence/funding
arithmetic in-model over supplied channels; measuring real
funding/appointment/information dependence OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CountervailingPower

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerArchitecture EpistemicPower

/-- Funded audit capacity: auditor, decider, dependence channels,
governance, cost and budget. -/
structure AuditCapacity where
  auditor : Institution
  decider : Institution
  dep : DependenceChannels
  gov : Governance
  cost : Nat
  budget : Nat

/-- Effective audit: substantive independence (1990) and the
audit is funded. Either leg alone is nominal. -/
def EffectiveAudit (a : AuditCapacity) : Prop :=
  SubstantivelyIndependent a.dep a.gov a.auditor a.decider ∧
    a.cost ≤ a.budget

/-- Canonical: auditor against bank, self-dependence, canonical
governance, cost inside budget. -/
def canonicalAudit : AuditCapacity :=
  ⟨auditorInst, bank, selfDependence, canonicalGovernance, 10, 100⟩

/-- L8 audit: constrains verification power, bank loses
self-validation, auditor gains, no shift, no new bottleneck,
capturable, challengeable. -/
def auditAudit : InterventionAudit :=
  ⟨PowerDomain.verification, bank, auditorInst,
    true, none, false, true, true⟩

/-- Effective audit implies nominal separation of the pair,
generally (1990 composed). -/
theorem effectiveAudit_nominal (a : AuditCapacity)
    (h : EffectiveAudit a) : NominallySeparated a.auditor a.decider :=
  substantive_imp_nominal h.1

/-- Headline (PARTIAL as a stage, proved in-model): effective
audit canonical, formal separation holds (1990), oversight
capacity 21 (1871), L8 audit passes, data-rights leg composed. -/
theorem independentAuditAndVerificationCapacity2028_canonical_check_PARTIAL :
    EffectiveAudit canonicalAudit ∧
      FormallySeparated canonicalMatrix ∧
      oversightCapacity canonicalGovernance = 21 ∧
      L8AuditPasses auditAudit ∧
      DataRightRespected canonicalDataRight :=
  ⟨⟨⟨countervailingCapacity1871_PARTIAL.2.2.2.2.2.2.2.1,
      by decide, by decide, by decide⟩, by decide⟩,
    authoritySeparation1990_PARTIAL.1,
    countervailingCapacity1871_PARTIAL.1, by decide,
    publicInformationAndDataRights2027_canonical_check_PARTIAL.1⟩

/-- Witness (Test A): headline applied -- auditor/bank nominally
separated and substantively independent, budget leg explicit,
audit domain verification. -/
theorem witness_2028 :
    NominallySeparated auditorInst bank ∧
      SubstantivelyIndependent selfDependence canonicalGovernance
        auditorInst bank ∧
      canonicalAudit.cost ≤ canonicalAudit.budget ∧
      auditAudit.constrained = PowerDomain.verification :=
  ⟨effectiveAudit_nominal canonicalAudit
      independentAuditAndVerificationCapacity2028_canonical_check_PARTIAL.1,
    independentAuditAndVerificationCapacity2028_canonical_check_PARTIAL.1.1,
    by decide, rfl⟩

/-- NEGATIVE (Test B, dropped hypotheses named): common
dependence destroys substantive independence while formal
separation stands (1990); a shared funder alone suffices;
unfunded audit is nominal; captured governance gives oversight
capacity 0 (1871) -- the countervailing auditor can be captured
through funding/appointment/information, not only control. -/
theorem audit_leg_drop_NEGATIVE :
    ¬ SubstantivelyIndependent commonDependence
        canonicalGovernance verifierInst registry ∧
      ¬ SubstantivelyIndependent sharedFunderDependence
          canonicalGovernance verifierInst registry ∧
      ¬ EffectiveAudit ⟨auditorInst, bank, selfDependence,
          canonicalGovernance, 101, 100⟩ ∧
      oversightCapacity capturedGovernance = 0 ∧
      FormallySeparated canonicalMatrix :=
  ⟨formal_not_substantive_NEGATIVE.2.2.1,
    formal_not_substantive_NEGATIVE.2.2.2.1,
    by intro h; exact absurd h.2 (by decide),
    captured_oversight_zero_NEGATIVE.1,
    formal_not_substantive_NEGATIVE.1⟩

/-- Hollow audit (Test D): same auditor/decider/governance flips
with dependence channels alone and with funding alone. -/
theorem audit_not_supplied_hollow :
    EffectiveAudit canonicalAudit ∧
      ¬ EffectiveAudit ⟨auditorInst, bank, commonDependence,
          canonicalGovernance, 10, 100⟩ ∧
      ¬ EffectiveAudit ⟨auditorInst, bank, selfDependence,
          canonicalGovernance, 101, 100⟩ :=
  ⟨independentAuditAndVerificationCapacity2028_canonical_check_PARTIAL.1,
    by intro h; exact h.1.2.1 rfl,
    audit_leg_drop_NEGATIVE.2.2.1⟩

end CountervailingPower

/-- General headline (Stage 2028, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `independentAuditAndVerificationCapacity2028_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem independentAuditAndVerificationCapacity2028_PARTIAL
    (a : AuditCapacity) (h : EffectiveAudit a) :
    NominallySeparated a.auditor a.decider :=
  effectiveAudit_nominal a h

#print axioms CountervailingPower.effectiveAudit_nominal
#print axioms CountervailingPower.independentAuditAndVerificationCapacity2028_canonical_check_PARTIAL
#print axioms CountervailingPower.independentAuditAndVerificationCapacity2028_PARTIAL
#print axioms CountervailingPower.witness_2028
#print axioms CountervailingPower.audit_leg_drop_NEGATIVE
#print axioms CountervailingPower.audit_not_supplied_hollow
