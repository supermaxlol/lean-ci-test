/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ModelManifestCommitment1921

/-!
# Model identity and version (Stage 1922, Wave VI)

Plan: distinguish model versions and prevent silent substitution.
Identity is the (family, version) pair inside the committed
manifest (Stage 1921); a version bump or family change does not open
the original commitment. A family-only identity check is shown to
accept the substituted version (NEGATIVE), so the version leg is
load-bearing. Who is authorised to declare a version, and registry
governance of model identities, are OPEN (Wave I issuer authority is
the credential analogue; no bridge is claimed here).

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

/-- Model identity: family and version together, never family alone. -/
structure ModelIdentity where
  family : Nat
  version : Nat
  deriving DecidableEq, Repr

def identityOf (m : ModelManifest) : ModelIdentity :=
  { family := m.family, version := m.version }

def canonicalIdentity : ModelIdentity := identityOf canonicalManifest

/-- The silently substituted model: same family, version 2. -/
def substitutedManifest : ModelManifest :=
  { canonicalManifest with version := 2 }

/-- Headline (PARTIAL as a stage): the canonical identity is
(10, 1); the substituted version and a different family both fail to
open the canonical commitment, while the canonical manifest opens
it. Silent substitution is therefore detectable at opening. -/
theorem modelIdentityAndVersion1922_canonical_check_PARTIAL :
    canonicalIdentity = { family := 10, version := 1 } ∧
    identityOf substitutedManifest ≠ canonicalIdentity ∧
    verifyManifestOpening (manifestCommitment canonicalManifest 0)
        substitutedManifest 0 = false ∧
    verifyManifestOpening (manifestCommitment canonicalManifest 0)
        { canonicalManifest with family := 11 } 0 = false ∧
    verifyManifestOpening (manifestCommitment canonicalManifest 0)
        canonicalManifest 0 = true := by
  decide

/-- Witness (Test A): identity distinguishes the two versions of one
family, and each opens exactly its own commitment. -/
theorem witness_1922 :
    identityOf canonicalManifest ≠ identityOf substitutedManifest ∧
    verifyManifestOpening (manifestCommitment substitutedManifest 0)
        substitutedManifest 0 = true ∧
    verifyManifestOpening (manifestCommitment substitutedManifest 0)
        canonicalManifest 0 = false := by
  decide

/-- NEGATIVE (Test B, version leg dropped): a family-only check
accepts the substituted version as the canonical model. -/
theorem version_leg_drop_NEGATIVE :
    substitutedManifest.family = canonicalManifest.family ∧
    identityOf substitutedManifest ≠ canonicalIdentity := by
  decide

/-- Hollow audit (Test D): flipping version or family flips the
identity and the commitment; neither is a supplied label. -/
theorem identity_not_supplied_hollow :
    identityOf { canonicalManifest with version := 3 } ≠
        canonicalIdentity ∧
    manifestCommitment substitutedManifest 0 ≠
      manifestCommitment canonicalManifest 0 := by
  decide

#print axioms VerifiableAI.modelIdentityAndVersion1922_canonical_check_PARTIAL
#print axioms VerifiableAI.version_leg_drop_NEGATIVE
#print axioms VerifiableAI.witness_1922

end VerifiableAI
