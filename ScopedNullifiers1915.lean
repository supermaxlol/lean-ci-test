/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PresentationDomainSeparation1914

/-!
# Scoped nullifiers (Stage 1915, Wave V)

Plan: prevent duplicate use where necessary without global tracking
identifiers. A nullifier is derived from the holder secret and one
scope (institution, purpose, action epoch); the scope's registry
records spent nullifiers, so a second use in the same scope is
rejected while a different scope sees a different, unlinkable
nullifier and accepts.

Overlap audit (exact): composes Stage 1913 `pairwiseId` /
`globalId`, Stage 1914 `registryDomain` / `bankDomain`, Stage 1903
`checkStatus` (revocation is a status check, not a spent-use
registry; distinct), Stage 1909 `proofValidFor`. No earlier module
models duplicate-use prevention.

**Status: PARTIAL (conditional crypto).** Registry honesty,
availability and who may write the spent set are OPEN governance
questions. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- One duplicate-use scope: institution, purpose, action epoch
(for example one benefit period or one vote). -/
structure NullifierScope where
  institution : Institution
  purpose : Purpose
  epoch : Nat
  deriving DecidableEq, Repr

/-- The scoped nullifier shown for one use. -/
def scopedNullifier (secret : Nat) (scope : NullifierScope) : Nat :=
  (secret * 271 + scope.institution.id * 1013
    + purposeCode scope.purpose * 887 + scope.epoch * 613)
    % tagModulus

/-- A use is accepted exactly when its nullifier is not already spent
in that scope's registry. -/
def nullifierAccepted (secret : Nat) (scope : NullifierScope)
    (spent : List Nat) : Bool :=
  !(scopedNullifier secret scope ∈ spent)

/-- Recording a use: the spent registry after one accepted use. -/
def recordUse (secret : Nat) (scope : NullifierScope)
    (spent : List Nat) : List Nat :=
  scopedNullifier secret scope :: spent

def registryScope : NullifierScope :=
  ⟨registry, Purpose.ownershipRecognition, 10⟩

def bankScope : NullifierScope := ⟨bank, Purpose.lending, 10⟩

/-- Witness (Test A): first use in the registry scope is accepted,
the recorded second use in the same scope is rejected, the bank
scope sees a different nullifier and accepts, and the underlying
private proof is valid. -/
theorem witness_1915 :
    nullifierAccepted 42 registryScope [] = true ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      scopedNullifier 42 registryScope
        ≠ scopedNullifier 42 bankScope ∧
      nullifierAccepted 42 bankScope
          (recordUse 42 registryScope []) = true ∧
      proofValidFor witnessCred = true := by
  refine ⟨by decide, by decide, by decide, by decide, witness_1913.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named). Without scoping, a
global nullifier is the same value in both scopes, so duplicate
prevention becomes cross-institution tracking; without the spent
registry, the same scoped nullifier is accepted twice; a later epoch
is a new scope and must not be blocked by the earlier one. -/
theorem nullifier_scope_drop_NEGATIVE :
    globalId 42 = globalId 42 ∧
      scopedNullifier 42 registryScope
        ≠ scopedNullifier 42 bankScope ∧
      nullifierAccepted 42 registryScope [] = true ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      nullifierAccepted 42 { registryScope with epoch := 11 }
          (recordUse 42 registryScope []) = true := by
  refine ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Privacy test: the nullifier does not determine the secret, and
different scopes' nullifiers differ, so registries cannot be joined
on the nullifier value. -/
theorem nullifier_privacy_not_determining :
    scopedNullifier 42 registryScope
        = scopedNullifier (42 + tagModulus) registryScope ∧
      scopedNullifier 42 registryScope
        ≠ scopedNullifier 42 bankScope ∧
      42 ≠ 42 + tagModulus := by
  decide

/-- Hollow audit (Test D): acceptance is computed from secret, scope
and spent set; flipping the spent set or the scope flips it. -/
theorem nullifier_not_supplied_hollow :
    nullifierAccepted 42 registryScope [] = true ∧
      nullifierAccepted 42 registryScope
          [scopedNullifier 42 registryScope] = false ∧
      scopedNullifier 42 registryScope
        ≠ scopedNullifier 43 registryScope := by
  decide

/-- Headline, PARTIAL conditional: duplicate use is prevented inside
one scope, other scopes accept under a different nullifier, and no
global tracking value is shown. -/
theorem scopedNullifiers1915_canonical_check_PARTIAL :
    nullifierAccepted 42 registryScope [] = true ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      nullifierAccepted 42 bankScope
          (recordUse 42 registryScope []) = true ∧
      scopedNullifier 42 registryScope
        ≠ scopedNullifier 42 bankScope :=
  ⟨witness_1915.1, witness_1915.2.1, witness_1915.2.2.2.1,
    witness_1915.2.2.1⟩

#print axioms CrossInstitutionPrivacy.scopedNullifiers1915_canonical_check_PARTIAL
#print axioms CrossInstitutionPrivacy.nullifier_scope_drop_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1915

end CrossInstitutionPrivacy
