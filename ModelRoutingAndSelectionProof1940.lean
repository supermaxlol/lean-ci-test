/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EvaluationIntegrity1939

/-!
# Model routing and selection proof (Stage 1940, Wave VIII)

Plan: establish which model and version handled each request. A
routing record binds the request nonce (Stage 1923), the selected
family and version (Stage 1922 identity, never family alone), the
selection policy code, and the selected manifest commitment
(Stage 1921). Verification checks all four legs against the actual
request and manifest, so silent substitution of version 2 for the
routed version 1, replay of the routing record to a fresh nonce,
and an unspecified selection policy each fail. This establishes
which model handled the request in-model; it does not establish
that the selection policy was legitimate, unbiased or optimal, and
real serving-path enforcement is OPEN.

**Status: PARTIAL.** Counts 0 closed-conditional / 2
NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace VerifiableAI

/-- A routing/selection record for one request. -/
structure RoutingRecord where
  requestNonce : Nat
  selectedFamily : Nat
  selectedVersion : Nat
  policyCode : Nat
  selectedCom : Nat
  deriving DecidableEq, Repr

/-- Routing check, leg by leg: nonce binding, selected identity
equals the manifest identity, manifest opening, specified policy. -/
def routeValid (rec : RoutingRecord) (q : InputRequest)
    (m : ModelManifest) : Bool :=
  (rec.requestNonce == q.nonce) &&
    (rec.selectedFamily == m.family) &&
    (rec.selectedVersion == m.version) &&
    verifyManifestOpening rec.selectedCom m 0 &&
    !(rec.policyCode == 0)

/-- Family-only selection check: the dropped-leg variant used by
the NEGATIVE, mirroring Stage 1922's version-leg failure. -/
def familyOnlyRoute (rec : RoutingRecord) (m : ModelManifest) :
    Bool :=
  rec.selectedFamily == m.family

/-- Canonical routing: nonce 77 request routed by policy 1 to model
(10, 1) with its manifest commitment. -/
def canonicalRouting : RoutingRecord :=
  { requestNonce := 77, selectedFamily := 10, selectedVersion := 1,
    policyCode := 1,
    selectedCom := manifestCommitment canonicalManifest 0 }

/-- Headline (PARTIAL as a stage): canonical routing verifies for
the canonical request and manifest; the substituted version, a
replayed nonce and an unspecified policy each fail; evaluation
integrity for the routed model (Stage 1939) composes as a separate
leg. -/
theorem modelRoutingAndSelectionProof1940_canonical_check_PARTIAL :
    routeValid canonicalRouting canonicalRequest canonicalManifest =
      true ∧
    routeValid canonicalRouting canonicalRequest
        substitutedManifest = false ∧
    routeValid canonicalRouting
        { canonicalRequest with nonce := 78 } canonicalManifest =
      false ∧
    routeValid { canonicalRouting with policyCode := 0 }
        canonicalRequest canonicalManifest = false ∧
    evalIntegrityFor canonicalEval canonicalManifest = true := by
  decide

/-- Witness (Test A): the routed identity is the canonical identity
and the routed model's execution proof is accepted (Stage 1927
verifier on the canonical statement), same request throughout. -/
theorem witness_1940 :
    canonicalRouting.selectedFamily = canonicalIdentity.family ∧
    canonicalRouting.selectedVersion = canonicalIdentity.version ∧
    canonicalRouting.requestNonce = canonicalRequest.nonce ∧
    verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925) = true := by
  decide

/-- NEGATIVE (Test B, version leg dropped): a family-only selection
check accepts the substituted version 2 as the routed model, while
the full routing check rejects it. Routing evidence without the
version leg does not establish which model handled the request. -/
theorem family_only_routing_NEGATIVE :
    familyOnlyRoute canonicalRouting substitutedManifest = true ∧
    routeValid canonicalRouting canonicalRequest
        substitutedManifest = false ∧
    identityOf substitutedManifest ≠ canonicalIdentity := by
  decide

/-- Hollow audit (Test D): flipping selected version or nonce flips
routing validity; selection is computed, not a supplied label. -/
theorem routing_not_supplied_hollow :
    routeValid canonicalRouting canonicalRequest canonicalManifest ≠
      routeValid { canonicalRouting with selectedVersion := 2 }
        canonicalRequest canonicalManifest ∧
    routeValid canonicalRouting canonicalRequest canonicalManifest ≠
      routeValid { canonicalRouting with requestNonce := 78 }
        canonicalRequest canonicalManifest := by
  decide

#print axioms VerifiableAI.modelRoutingAndSelectionProof1940_canonical_check_PARTIAL
#print axioms VerifiableAI.family_only_routing_NEGATIVE
#print axioms VerifiableAI.witness_1940

end VerifiableAI
