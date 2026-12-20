/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProofRequestSemantics1905
import InstitutionalDataBoundary1827

/-!
# Purpose-bound proof request (Stage 1906, Wave IV)

Plan: bind a request to its declared institutional purpose. The
Stage 1905 request's purpose, rule version and nonce are sealed
into the Stage 1902 `ProofContext` the presentation is bound to,
so a proof made for ownership recognition cannot be replayed to
a lending, employment or health-care purpose, a different rule
version, or a fresh nonce. Purpose codes are fixed here once:
ownership recognition is 5, matching the Wave III witness
context, so the canonical path is one path, not a copy.

Overlap audit (exact): composes Stage 1905
`canonicalProofRequest`, Stage 1902 `bindProof` / `verifyBound`,
Stage 1904 `privateEligibilityAccepted` / `eligibilityView`,
Stage 1827 `data_boundary_no_cross_purpose` (`CanAccess`) and
Stage 1824 `Purpose`. 1827 binds data access to purpose; it does
not bind a proof presentation. 1902 binds a context; it does not
derive that context from a request. This stage is the join.
No superseded index draft kept.

**Status: PARTIAL (conditional).** Binding is proved against the
abstract tag interface; metadata correlation and issuer-verifier
collusion are Wave V, concrete proof system OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- Fixed purpose codes sealed into proof contexts. Ownership
recognition is 5, the Wave III witness context's purpose. -/
def purposeCode : Purpose → Nat
  | Purpose.lending => 1
  | Purpose.employment => 2
  | Purpose.healthCare => 3
  | Purpose.ownershipRecognition => 5

/-- The presentation context a request determines: verifier,
declared purpose code, exact rule version, challenge nonce.
Nothing about the holder or credential enters it. -/
def contextOfRequest (req : ProofRequest) (verifier : Nat) :
    PrivateEligibility.ProofContext where
  verifier := verifier
  purpose := purposeCode req.purpose
  ruleVersion := req.ruleVersion
  nonce := req.nonce

/-- A context is purpose-bound to a request when its purpose,
rule version and nonce are exactly the request's. -/
def PurposeBound (req : ProofRequest) (ctx : PrivateEligibility.ProofContext) :
    Prop :=
  ctx.purpose = purposeCode req.purpose ∧
    ctx.ruleVersion = req.ruleVersion ∧ ctx.nonce = req.nonce

/-- Canonical gate context: the canonical request presented to
verifier 21. It differs from the Wave III witness context only
in rule version (1, the recognition gate's, against 3), which
is exactly the Stage 1908 exact-version join. -/
def canonicalGateContext : PrivateEligibility.ProofContext :=
  contextOfRequest canonicalProofRequest 21

/-- The canonical presentation sealed to the canonical gate
context. -/
def canonicalBound : BoundProof :=
  bindProof canonicalGateContext witnessCred.id

/-- Witness (Test A): the canonical context is purpose-bound to
the canonical request, the sealed presentation verifies in it,
and the full private eligibility proof is accepted in that
context with no disclosure. -/
theorem witness_1906 :
    PurposeBound canonicalProofRequest canonicalGateContext ∧
      verifyBound canonicalGateContext witnessCred.id
          canonicalBound = true ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
          canonicalGateContext witnessSnapshot 10
          witnessPossession witnessSigTag canonicalBound = true ∧
      canonicalGateContext.purpose = 5 :=
  ⟨⟨rfl, rfl, rfl⟩, by decide, by decide, rfl⟩

/-- NEGATIVE (Test B, dropped hypothesis: same purpose). The
identical sealed proof presented under a lending purpose, an
employment purpose, a different rule version or a replayed
nonce is rejected in each case; and on the data side the bank
has no health access for lending (Stage 1827), so neither the
proof nor the data crosses purpose. -/
theorem purpose_replay_NEGATIVE :
    verifyBound { canonicalGateContext with purpose := 1 }
        witnessCred.id canonicalBound = false ∧
      verifyBound { canonicalGateContext with purpose := 2 }
        witnessCred.id canonicalBound = false ∧
      verifyBound { canonicalGateContext with ruleVersion := 3 }
        witnessCred.id canonicalBound = false ∧
      verifyBound { canonicalGateContext with nonce := 54321 }
        witnessCred.id canonicalBound = false ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨by decide, by decide, by decide, by decide,
    data_boundary_no_cross_purpose.1⟩

/-- Privacy test: purpose binding exposes no private value. A
second credential aged 35 with different identity attributes
is accepted in the same canonical context and produces the
identical verifier view with empty disclosure. -/
theorem purpose_privacy_not_determining :
    privateEligibilityAccepted witnessIssuerEntry
        { witnessCred with
          attrs := [(Attr.age, 35), (Attr.income, 1),
            (Attr.govId, 111999), (Attr.address, 222555),
            (Attr.birthDate, 19900101)] }
        canonicalGateContext witnessSnapshot 10
        witnessPossession witnessSigTag canonicalBound = true ∧
      eligibilityView witnessCred canonicalGateContext
          witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.income, 1),
                (Attr.govId, 111999), (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot ∧
      (eligibilityView witnessCred canonicalGateContext
        witnessSnapshot).disclosed = [] := by
  decide

/-- Hollow audit (Test D): acceptance is computed from the
sealed context, not supplied; flipping only the purpose code
flips verification of the same proof object. -/
theorem purpose_not_supplied_hollow :
    verifyBound canonicalGateContext witnessCred.id
        canonicalBound = true ∧
      verifyBound { canonicalGateContext with purpose := 3 }
        witnessCred.id canonicalBound = false ∧
      purposeCode Purpose.ownershipRecognition
        ≠ purposeCode Purpose.lending := by
  decide

/-- Headline, PARTIAL conditional: the request determines the
presentation context, the canonical proof verifies and is
accepted only inside its declared purpose, rule version and
nonce, and cross-purpose replay is rejected. -/
theorem purposeBoundProofRequest1906_canonical_check_PARTIAL :
    PurposeBound canonicalProofRequest canonicalGateContext ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
          canonicalGateContext witnessSnapshot 10
          witnessPossession witnessSigTag canonicalBound = true ∧
      verifyBound { canonicalGateContext with purpose := 1 }
        witnessCred.id canonicalBound = false ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨witness_1906.1, witness_1906.2.2.1,
    purpose_replay_NEGATIVE.1, purpose_replay_NEGATIVE.2.2.2.2⟩

#print axioms PrivacyGate.purposeBoundProofRequest1906_canonical_check_PARTIAL
#print axioms PrivacyGate.purpose_replay_NEGATIVE
#print axioms PrivacyGate.witness_1906

end PrivacyGate
