/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ModelIdentityAndVersion1922

/-!
# Input request commitment (Stage 1923, Wave VI)

Plan: bind an inference request to a specified input or private
input commitment. The request carries input tokens, a challenge
nonce and a purpose code; all three enter the encoding committed
through Stage 1890. Changing input, nonce or purpose fails the
opening, so a proof for one request does not replay to another
(Stage 1902 context binding for credentials is imported via Stage
1921 and bridged below: `requestContext1902`,
`input_request_context_bridge1923`).
Hiding of a private input is OPEN: the identity commitment leaks
the encoding (Stage 1921 NEGATIVE), so privacy needs a concrete
hiding scheme under registered assumptions.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

open InstitutionalAccessControl

/-- An inference request: input tokens, nonce, declared purpose. -/
structure InputRequest where
  tokens : List Nat
  nonce : Nat
  purposeCode : Nat
  deriving DecidableEq, Repr

def encodeRequest (q : InputRequest) : Nat :=
  (q.nonce * 100 + q.purposeCode) * 1000000 + encodeWeights q.tokens

def requestCommitment (q : InputRequest) (rand : Nat) : Nat :=
  identityCommitment.commit (encodeRequest q) rand

def verifyRequestOpening (com : Nat) (q : InputRequest)
    (rand : Nat) : Bool :=
  identityCommitment.verifyOpen com (encodeRequest q) rand

def canonicalRequest : InputRequest :=
  { tokens := [4, 9], nonce := 77, purposeCode := 1 }

/-- Headline (PARTIAL as a stage): the canonical request opens its
commitment; a changed input, a fresh nonce (replay to a new
challenge) and a changed purpose each fail the opening. Binding at
encoding level is inherited from Stage 1890 via Stage 1921's
pattern. -/
theorem inputRequestCommitment1923_canonical_check_PARTIAL :
    verifyRequestOpening (requestCommitment canonicalRequest 0)
        canonicalRequest 0 = true ∧
    verifyRequestOpening (requestCommitment canonicalRequest 0)
        { canonicalRequest with tokens := [4, 10] } 0 = false ∧
    verifyRequestOpening (requestCommitment canonicalRequest 0)
        { canonicalRequest with nonce := 78 } 0 = false ∧
    verifyRequestOpening (requestCommitment canonicalRequest 0)
        { canonicalRequest with purposeCode := 2 } 0 = false := by
  decide

/-- Witness (Test A): two requests differing only in nonce have
different commitments and cross-openings fail. -/
theorem witness_1923 :
    requestCommitment canonicalRequest 0 ≠
      requestCommitment { canonicalRequest with nonce := 78 } 0 ∧
    verifyRequestOpening
        (requestCommitment { canonicalRequest with nonce := 78 } 0)
        canonicalRequest 0 = false := by
  decide

/-- NEGATIVE (Test B, nonce leg dropped): an input-only commitment
is identical across nonces, so the same proof replays to a fresh
challenge; and the identity commitment leaks the request encoding,
so private-input hiding does not hold. -/
theorem request_nonce_hiding_drop_NEGATIVE :
    encodeWeights canonicalRequest.tokens =
      encodeWeights { canonicalRequest with nonce := 78 }.tokens ∧
    requestCommitment canonicalRequest 0 =
      encodeRequest canonicalRequest := by
  decide

/-- Hollow audit (Test D): flipping a token or the purpose flips
the commitment; it is computed from the request. -/
theorem request_not_supplied_hollow :
    requestCommitment canonicalRequest 0 ≠
      requestCommitment { canonicalRequest with tokens := [5, 9] } 0 ∧
    requestCommitment canonicalRequest 0 ≠
      requestCommitment { canonicalRequest with purposeCode := 9 } 0 := by
  decide

/-- Bridge to Stage 1902: the credential-presentation context an
inference request determines once a verifier and a rule version are
supplied. The request itself carries neither, so both are named
supplied legs of the bridge, not derived from the request; the
purpose code and nonce are carried across exactly. -/
def requestContext1902 (verifier ruleVersion : Nat)
    (q : InputRequest) : PrivateEligibility.ProofContext where
  verifier := verifier
  purpose := q.purposeCode
  ruleVersion := ruleVersion
  nonce := q.nonce

/-- The request encoding sealed to its bridged Stage 1902 context by
Stage 1902 `bindProof`. -/
def requestBoundProof1902 (verifier ruleVersion : Nat)
    (q : InputRequest) : PrivateEligibility.BoundProof :=
  PrivateEligibility.bindProof (requestContext1902 verifier ruleVersion q)
    (encodeRequest q)

/-- Bridge headline (PARTIAL as a stage): for every supplied
verifier and rule version and every request, the sealed request
verifies in its bridged context (Stage 1902 `bound_completeness`,
composed) and the request opens its Stage 1890 commitment (Stage
1890 correctness, composed). Context binding and commitment opening
are two legs of one request, neither replacing the other. -/
theorem input_request_context_bridge1923 (verifier ruleVersion : Nat)
    (q : InputRequest) :
    PrivateEligibility.verifyBound
        (requestContext1902 verifier ruleVersion q) (encodeRequest q)
        (requestBoundProof1902 verifier ruleVersion q) = true ∧
      verifyRequestOpening (requestCommitment q 0) q 0 = true :=
  ⟨PrivateEligibility.bound_completeness _ _,
    commitmentSchemeAbstraction1890_PARTIAL.1 (encodeRequest q) 0⟩

/-- Witness (Test A) for the bridge: the canonical request sealed
for verifier 21 under rule version 3 verifies in its bridged
context, and the identical sealed proof is rejected against a fresh
nonce and under a changed purpose -- replay across contexts fails at
the Stage 1902 layer as it does at the commitment layer. -/
theorem witness_bridge1923 :
    PrivateEligibility.verifyBound
        (requestContext1902 21 3 canonicalRequest)
        (encodeRequest canonicalRequest)
        (requestBoundProof1902 21 3 canonicalRequest) = true ∧
      PrivateEligibility.verifyBound
          (requestContext1902 21 3
            { canonicalRequest with nonce := 78 })
          (encodeRequest canonicalRequest)
          (requestBoundProof1902 21 3 canonicalRequest) = false ∧
      PrivateEligibility.verifyBound
          (requestContext1902 21 3
            { canonicalRequest with purposeCode := 2 })
          (encodeRequest canonicalRequest)
          (requestBoundProof1902 21 3 canonicalRequest) = false :=
  ⟨(input_request_context_bridge1923 21 3 canonicalRequest).1,
    by decide, by decide⟩

/-- NEGATIVE (Test B, dropped hypothesis: the supplied verifier
leg). The request commitment opening names no verifier at all: it
verifies identically whatever verifier is supplied to the bridge, so
dropping the verifier leg leaves a proof that replays across
verifiers; the sealed proof, by contrast, is rejected by a different
verifier. The supplied leg is load-bearing and is not derived from
the request. -/
theorem request_context_verifier_drop_NEGATIVE :
    (∀ verifier : Nat,
      verifyRequestOpening (requestCommitment canonicalRequest 0)
        canonicalRequest 0 = true ∧
      (requestContext1902 verifier 3 canonicalRequest).verifier =
        verifier) ∧
      PrivateEligibility.verifyBound
          (requestContext1902 22 3 canonicalRequest)
          (encodeRequest canonicalRequest)
          (requestBoundProof1902 21 3 canonicalRequest) = false :=
  ⟨fun verifier =>
    ⟨(input_request_context_bridge1923 verifier 3
      canonicalRequest).2, rfl⟩, by decide⟩

/-- Hollow audit (Test D) for the bridge: flipping the nonce or the
purpose flips the bridged context itself, so the context is computed
from the request, not supplied as a verdict. -/
theorem request_context_not_supplied_hollow :
    requestContext1902 21 3 canonicalRequest ≠
        requestContext1902 21 3
          { canonicalRequest with nonce := 78 } ∧
      requestContext1902 21 3 canonicalRequest ≠
        requestContext1902 21 3
          { canonicalRequest with purposeCode := 2 } := by
  decide

#print axioms VerifiableAI.input_request_context_bridge1923
#print axioms VerifiableAI.witness_bridge1923
#print axioms VerifiableAI.request_context_verifier_drop_NEGATIVE
#print axioms VerifiableAI.request_context_not_supplied_hollow
#print axioms VerifiableAI.inputRequestCommitment1923_canonical_check_PARTIAL
#print axioms VerifiableAI.request_nonce_hiding_drop_NEGATIVE
#print axioms VerifiableAI.witness_1923

end VerifiableAI
