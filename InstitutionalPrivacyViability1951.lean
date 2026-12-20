/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IndependentVerificationAndAudit1950

/-!
# Institutional privacy viability (Stage 1951, Wave IX)

Plan: preserve privacy, appeal, correction and institutional
accountability under defined disturbances. The maintenance
policy of Stages 1862-1863 preserves institutional viability
(evidence, authority, appeal, revision, access) along every
disturbance trajectory; this stage joins that preservation
to the Wave IX privacy legs: default minimal disclosure,
purpose limitation, non-coercive demand, review route and
audit separation all hold on the canonical path while
viability is maintained under disturbance.

Overlap audit (exact): composes Stage 1863
`maintenance_trajectory_viable` /
`contestability_access_preservation`, Stage 1861
`canonical_institutional_viability`, Stage 1862
`idle_action_breaks_viability_NEGATIVE`, Stages 1945-1950
legs. 1861-1863 preserve viability without privacy legs;
the joint privacy-viability statement is new.

**Status: PARTIAL (conditional).** Preservation is proved
in-model for the defined disturbance set; disturbances
outside the model (capture of the maintenance policy itself,
legal compulsion) are OPEN. Counts 0/2/10 unchanged. No
repo edit or publish.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- A constant disturbance sequence: facility withdrawn at
every step, the defined disturbance of Stage 1863. -/
def constDisturbance (_t : Nat) : Disturbance :=
  Disturbance.facilityWithdrawn

/-- Privacy viability of the canonical configuration:
institutional viability holds, disclosure is at the default,
processing is purpose-limited, the demand is non-coercive,
the review route is valid and audit is separated. -/
def PrivacyViable : Prop :=
  InstitutionalViability canonicalInstitutionalState ∧
    canonicalReceipt.disclosed = [] ∧
    processingAllowed canonicalProofRequest
      Purpose.ownershipRecognition = true ∧
    coerciveDemand canonicalProofRequest = false ∧
    ProofAppealValid canonicalGovernance recognitionGateSpec
      canonicalProofAppeal ∧
    auditSeparated canonicalGovernance verifierInst registry

/-- Witness (Test A): the canonical configuration is privacy
viable, composing Stages 1861 and 1945-1950 on one path. -/
theorem witness_1951 : PrivacyViable :=
  ⟨canonical_institutional_viability, by decide, witness_1946.1,
    witness_1948.1, witness_1911.1, witness_1950.1⟩

/-- Preservation under disturbance: under the maintenance
policy, institutional viability holds at every step of the
constant-disturbance trajectory from the canonical state,
and the privacy legs of the configuration are unchanged
(they are properties of the request, receipt and governance,
not of the disturbed facility). -/
theorem privacy_viability_preserved :
    (∀ t : Nat, InstitutionalViability
      (trajectory maintenancePolicy constDisturbance
        canonicalInstitutionalState t)) ∧
      PrivacyViable :=
  ⟨maintenance_trajectory_viable canonicalInstitutionalState
      canonical_institutional_viability constDisturbance,
    witness_1951⟩

/-- NEGATIVE (Test B, dropped hypothesis: maintenance). The
idle action breaks viability: preservation is not automatic
and privacy rights on paper do not maintain themselves
(Stage 1862 leg composed). -/
theorem idle_breaks_privacy_viability_NEGATIVE :
    ¬ InstitutionalViability
        (successorState canonicalInstitutionalState idleAction
          Disturbance.facilityWithdrawn) :=
  idle_action_breaks_viability_NEGATIVE.2.1

/-- Privacy test: throughout, the receipt discloses nothing
and aggregation across purposes remains forbidden, so
disturbance response does not become a profiling channel. -/
theorem institutional_privacy_viability_privacy :
    canonicalReceipt.disclosed = [] ∧
      aggregationPermitted canonicalProofRequest
        { canonicalProofRequest with purpose := Purpose.lending }
        = false :=
  ⟨by decide, universal_profile_NEGATIVE.1⟩

/-- Hollow audit (Test D): viability is computed from the
state and policy; maintenance preserves it and idleness
breaks it, so neither leg is a supplied field. -/
theorem privacy_viability_not_supplied_hollow :
    InstitutionalViability canonicalInstitutionalState ∧
      ¬ InstitutionalViability
        (successorState canonicalInstitutionalState idleAction
          Disturbance.facilityWithdrawn) :=
  ⟨canonical_institutional_viability,
    idle_breaks_privacy_viability_NEGATIVE⟩

/-- Headline, PARTIAL conditional: privacy, appeal,
correction route and accountability hold jointly on the
canonical configuration and institutional viability is
preserved under the defined disturbance by maintenance,
while idleness breaks it. -/
theorem institutionalPrivacyViability1951_PARTIAL :
    PrivacyViable ∧
      (∀ t : Nat, InstitutionalViability
        (trajectory maintenancePolicy constDisturbance
          canonicalInstitutionalState t)) ∧
      ¬ InstitutionalViability
        (successorState canonicalInstitutionalState idleAction
          Disturbance.facilityWithdrawn) :=
  ⟨witness_1951, privacy_viability_preserved.1,
    idle_breaks_privacy_viability_NEGATIVE⟩

#print axioms PrivacyConstitution.institutionalPrivacyViability1951_PARTIAL
#print axioms PrivacyConstitution.idle_breaks_privacy_viability_NEGATIVE
#print axioms PrivacyConstitution.witness_1951

end PrivacyConstitution
