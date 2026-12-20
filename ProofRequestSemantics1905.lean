/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivateEligibilityCapstone1904
import GateOutcomeSemantics1822
import ContextualDataProjection1824

/-!
# Proof request semantics (Stage 1905, Wave IV)

Plan: define precisely what an institution may request someone to
prove. A request names the gate, the requesting institution, the
declared purpose (Stage 1824 `Purpose`), one predicate over a
private attribute (Stage 1899 `Predicate`), any attributes whose
exact disclosure is requested, the exact rule version and a fresh
nonce. It carries no holder, credential or attribute value: the
request is a question, not a data collection form. Identity
attributes (government id, address, birth date) are never
requestable, as predicate attribute or as disclosure; whether a
non-identity exact disclosure is necessary is Stage 1907, whether
the purpose binds the presentation is Stage 1906, and whether
the rule version is the applicable one is Stage 1908. A
well-formed request does not establish that the institution is
legitimately entitled to ask, nor that a valid proof must be
approved (Stage 1909).

Overlap audit (exact): composes Stage 1904
`privateEligibilityAccepted` / `witness_1904`, Stage 1822
`witness_1822` over Stage 1818 `GateOutcome` / `evaluate`, and
Stage 1824 `Purpose`. No earlier module defines a proof request:
1824 `project` / 1827 `CanAccess` govern data an institution
already holds, 1902 `ProofContext` binds a presentation, neither
states what may be asked. No superseded index draft kept.

**Status: PARTIAL (conditional).** Request shape only; authority
to demand a proof, holder consent and concrete proof system are
OPEN (Waves V/IX). Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- Attributes no institution may ever request, exactly or as the
predicate attribute: the Wave III demonstration attributes. -/
def neverRequestable : List Attr :=
  [Attr.govId, Attr.address, Attr.birthDate]

/-- What an institution asks a holder to prove: gate, institution,
declared purpose, one predicate, exact disclosures requested,
exact rule version, challenge nonce. No field can carry a
credential, a holder secret or an attribute value. -/
structure ProofRequest where
  gate : GateId
  institution : Institution
  purpose : Purpose
  predicate : Predicate
  requestedAttrs : List Attr
  ruleVersion : Nat
  nonce : Nat
  deriving DecidableEq, Repr

/-- A request is well-formed in shape when the nonce is fresh
(non-zero), the predicate is over a non-identity attribute, and
no requested exact disclosure is an identity attribute.
Necessity of non-identity disclosure is Stage 1907. -/
def WellFormedProofRequest (req : ProofRequest) : Prop :=
  req.nonce ≠ 0 ∧
    req.predicate.attr ∉ neverRequestable ∧
    ∀ a ∈ req.requestedAttrs, a ∉ neverRequestable

instance (req : ProofRequest) :
    Decidable (WellFormedProofRequest req) := by
  unfold WellFormedProofRequest; infer_instance

/-- Boolean form of request shape, for the gate decision. -/
def lawfulRequestShape (req : ProofRequest) : Bool :=
  decide (WellFormedProofRequest req)

/-- A request matches a gate specification when it is addressed
to that gate, from that gate's institution, under that gate's
exact rulebook version. -/
def RequestMatchesGate (spec : GateSpec) (req : ProofRequest) :
    Prop :=
  req.gate = spec.gate ∧ req.institution = spec.institution ∧
    req.ruleVersion = spec.rulebook.version.version

/-- Canonical request on the common path: the registry asks, for
ownership recognition under rule version 1, for a proof of
age at least 18, requesting no exact disclosure at all. -/
def canonicalProofRequest : ProofRequest where
  gate := recognitionGate
  institution := registry
  purpose := Purpose.ownershipRecognition
  predicate := ⟨Attr.age, 18⟩
  requestedAttrs := []
  ruleVersion := 1
  nonce := 12345

/-- Witness (Test A): the canonical request is well-formed,
matches the recognition gate exactly, that gate approves the
canonical claim (Stage 1822), and the canonical credential's
private eligibility proof is accepted (Stage 1904). The request
and the proof are about the same gate and predicate. -/
theorem witness_1905 :
    WellFormedProofRequest canonicalProofRequest ∧
      RequestMatchesGate recognitionGateSpec
        canonicalProofRequest ∧
      GrantsAccess (evaluate recognitionGateSpec herdClaim
        canonicalEvidence [] 10).outcome ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
          witnessContext witnessSnapshot 10 witnessPossession
          witnessSigTag witnessBound = true :=
  ⟨by decide, ⟨rfl, rfl, rfl⟩, witness_1822.1, witness_1904.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: identity attributes are
never requestable). Asking for the government id, the address,
the birth date, or a predicate over the birth date each makes
the same request ill-formed; a zero nonce (replayable request)
does too. Every other field is unchanged. -/
theorem request_identity_NEGATIVE :
    ¬ WellFormedProofRequest
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } ∧
      ¬ WellFormedProofRequest
        { canonicalProofRequest with
          requestedAttrs := [Attr.address] } ∧
      ¬ WellFormedProofRequest
        { canonicalProofRequest with
          requestedAttrs := [Attr.birthDate] } ∧
      ¬ WellFormedProofRequest
        { canonicalProofRequest with
          predicate := ⟨Attr.birthDate, 20080101⟩ } ∧
      ¬ WellFormedProofRequest
        { canonicalProofRequest with nonce := 0 } := by
  decide

/-- Privacy test: the request determines no private value. Two
credentials of exact ages 20 and 35, with different government
ids and birth dates, satisfy the same canonical predicate, and
the request addressed to both is one and the same object with
no disclosure requested. -/
theorem request_privacy_not_determining :
    (predicateView witnessCred canonicalProofRequest.predicate).result
        = true ∧
      (predicateView
          { witnessCred with
            attrs := [(Attr.age, 35), (Attr.govId, 111999),
              (Attr.address, 222555), (Attr.birthDate, 19900101)] }
          canonicalProofRequest.predicate).result = true ∧
      canonicalProofRequest.requestedAttrs = [] ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 := by
  decide

/-- Hollow audit (Test D): well-formedness is computed from the
request fields, not supplied; changing only the requested
attributes or only the nonce flips it. -/
theorem request_not_supplied_hollow :
    lawfulRequestShape canonicalProofRequest = true ∧
      lawfulRequestShape
          { canonicalProofRequest with
            requestedAttrs := [Attr.govId] } = false ∧
      lawfulRequestShape
          { canonicalProofRequest with nonce := 0 } = false := by
  decide

/-- Headline, PARTIAL conditional: a proof request is a bounded
question to a named gate for a declared purpose under an exact
rule version, identity attributes are never requestable, and
the canonical request matches the recognition gate whose
decision and whose private proof both succeed in-model. -/
theorem proofRequestSemantics1905_canonical_check_PARTIAL :
    WellFormedProofRequest canonicalProofRequest ∧
      RequestMatchesGate recognitionGateSpec
        canonicalProofRequest ∧
      ¬ WellFormedProofRequest
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } ∧
      canonicalProofRequest.requestedAttrs = [] :=
  ⟨witness_1905.1, witness_1905.2.1, request_identity_NEGATIVE.1,
    rfl⟩

#print axioms PrivacyGate.proofRequestSemantics1905_canonical_check_PARTIAL
#print axioms PrivacyGate.request_identity_NEGATIVE
#print axioms PrivacyGate.witness_1905

end PrivacyGate
