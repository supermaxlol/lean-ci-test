/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContradictionUncertaintyAndAbstention1935
import PrivacyPreservingGateCapstone1912

/-!
# Evidence-grounded output capstone (Stage 1936, Wave VII)
-- Theorem D (evidence leg, joined to the gate decision below)

Plan: produce a verifiable output with a complete evidence trail,
as a certificate with multiple independent statuses rather than a
"hallucination-free" label. Theorem D traces Source -> Evidence ->
Credential -> Proof -> Rule -> Decision and establishes which links
are cryptographically verified, which depend on authority, which on
semantic evaluation and which remain human judgment. This capstone
closes the Source -> Evidence -> Proof segment on the canonical
path: execution verified (Wave VI Theorem C), source provenance,
snapshot inclusion, retrieval trace, tool provenance, citation
integrity and in-model claim support each verified as separate
statuses -- while contradiction refers the claim for human review
and factual truth is explicitly not established (output 5, correct
answer 6). The Credential -> Rule -> Decision links are joined
below (`evidence_gate_join1936_PARTIAL`): Stage 1912
`privacyPreservingGateCapstone1912_PARTIAL` and
`canonicalGateOutcome` are composed with this certificate on one
tuple, adding credential, rule-version and decision statuses
without collapsing them into the evidence statuses -- the gate
approves while the assessment still refers for human review and
factual truth is still not established. Semantic support, source
truth and rule legitimacy remain OPEN.

**Status: PARTIAL.** Counts 0 closed-conditional / 2
NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace VerifiableAI

/-- Multi-status evidence certificate. No single verified label:
each status is a separate leg, and factual truth is a leg that
this machinery does not establish. -/
structure EvidenceCertificate where
  executionVerified : Bool
  sourceProvenance : Bool
  snapshotInclusion : Bool
  retrievalTraceValid : Bool
  toolProvenance : Bool
  citationIntegrity : Bool
  claimSupport : Bool
  assessment : Assessment
  factualTruthEstablished : Bool
  deriving DecidableEq, Repr

/-- Certificate computed from the canonical path legs, not
supplied: every field is the corresponding stage check. -/
def canonicalCertificate : EvidenceCertificate :=
  { executionVerified :=
      verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925),
    sourceProvenance := provenanceRecorded canonicalSourceA,
    snapshotInclusion :=
      canonicalSnapshot.items.contains canonicalSourceA,
    retrievalTraceValid := traceValid canonicalSnapshot canonicalTrace,
    toolProvenance :=
      verifyToolCallOpening (toolCallCommitment canonicalToolCall)
        canonicalToolCall,
    citationIntegrity :=
      citationIntegrity canonicalSnapshot canonicalTrace
        canonicalSourceA,
    claimSupport := claimSupportedBy canonicalClaim canonicalSourceA,
    assessment :=
      assess canonicalClaim [canonicalSourceA, canonicalSourceB],
    factualTruthEstablished := false }

/-- Headline (PARTIAL as a stage) -- Theorem D evidence segment:
(1) any accepted execution proof has output equal to execution of
the witnessed committed model/input/semantics (Stage 1928 composed);
(2) every evidence-trail status on the canonical path verifies;
(3) the assessment is human review under contradiction and factual
truth is not established. Verified trail, unresolved claim. -/
theorem evidenceGroundedOutputCapstone1936_PARTIAL :
    (∀ (x : InferenceStatement) (p : InferenceProof),
      verifyInference x p = true →
      p.output = execute p.manifest p.request p.semantics) ∧
    canonicalCertificate.executionVerified = true ∧
    canonicalCertificate.sourceProvenance = true ∧
    canonicalCertificate.snapshotInclusion = true ∧
    canonicalCertificate.retrievalTraceValid = true ∧
    canonicalCertificate.toolProvenance = true ∧
    canonicalCertificate.citationIntegrity = true ∧
    canonicalCertificate.claimSupport = true ∧
    canonicalCertificate.assessment = Assessment.humanReview 1 ∧
    canonicalCertificate.factualTruthEstablished = false ∧
    canonicalClaim.statedValue ≠ correctAnswer1928 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  intro x p h
  exact (verifiableInferenceCapstone1928_PARTIAL.1 x p h).1

/-- Witness (Test A): the complete trail on one path -- claim,
graph link, trace, snapshot, tool and execution all name the same
value 5, with B's contradiction carried, not hidden. -/
theorem witness_1936 :
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToA 1) = true ∧
    canonicalClaim.statedValue = canonicalToolCall.outputValue ∧
    canonicalCertificate.assessment = Assessment.humanReview 1 ∧
    canonicalCertificate.factualTruthEstablished = false := by
  decide

/-- NEGATIVE (Test B, truth leg): the general claim "complete
verified evidence trail implies true output" is false in this very
model. Every trail status verifies, yet the claim value is not the
correct answer and assessment refers for human review. A
hallucination-free label on this certificate would be a false
claim; execution plus provenance plus integrity plus in-model
support is not truth (plan failure mode 5, Stage 1928 composed). -/
theorem evidence_trail_not_truth_NEGATIVE :
    canonicalCertificate.executionVerified = true ∧
    canonicalCertificate.citationIntegrity = true ∧
    canonicalCertificate.claimSupport = true ∧
    canonicalClaim.statedValue ≠ correctAnswer1928 ∧
    ¬ (∀ (x : InferenceStatement) (p : InferenceProof),
        verifyInference x p = true → p.output = correctAnswer1928) :=
  ⟨by decide, by decide, by decide, by decide,
    execution_not_truth_NEGATIVE⟩

/-- Hollow audit (Test D): removing the contradicting source flips
the assessment leg and flipping the claim value flips support;
certificate statuses are computed from the trail legs. -/
theorem certificate_not_supplied_hollow :
    assess canonicalClaim [canonicalSourceA, canonicalSourceB] ≠
      assess canonicalClaim [canonicalSourceA] ∧
    claimSupportedBy canonicalClaim canonicalSourceA ≠
      claimSupportedBy { canonicalClaim with statedValue := 6 }
        canonicalSourceA ∧
    canonicalCertificate.factualTruthEstablished = false := by
  decide

/-- The joined Theorem D certificate: the evidence certificate
together with the credential, rule-version and decision statuses of
the Stage 1912 gate path, as separate fields. No status is derived
from another by this structure; each field is its own stage check. -/
structure JoinedCertificate1936 where
  evidence : EvidenceCertificate
  credentialValid : Bool
  ruleVersionExact : Bool
  decision : InstitutionalAccessControl.GateOutcome
  deriving DecidableEq, Repr

/-- Canonical joined certificate, computed from the canonical legs:
the evidence certificate of this stage, Stage 1909 `proofValidFor`
on the canonical credential, Stage 1908 `exactVersionCheck` on the
canonical request and context, and Stage 1909
`canonicalGateOutcome`. -/
def canonicalJoinedCertificate1936 : JoinedCertificate1936 :=
  { evidence := canonicalCertificate,
    credentialValid := PrivacyGate.proofValidFor
      PrivateEligibility.witnessCred,
    ruleVersionExact := PrivacyGate.exactVersionCheck
      InstitutionalAccessControl.recognitionGateSpec
      PrivacyGate.canonicalProofRequest
      PrivacyGate.canonicalGateContext,
    decision := PrivacyGate.canonicalGateOutcome }

/-- Gate-join headline (PARTIAL as a stage) -- Theorem D joined:
Source -> Evidence -> Credential -> Proof -> Rule -> Decision on
one tuple. The evidence segment composes
`evidenceGroundedOutputCapstone1936_PARTIAL` (execution, provenance,
snapshot, trace, tool, citation and support statuses verified;
assessment human review; factual truth not established) and the
gate segment composes Stage 1912
`privacyPreservingGateCapstone1912_PARTIAL` (decision approved,
minimum disclosure, exact rule version, receipt disclosing
nothing, independent appeal valid). The statuses are added, not
collapsed: approval coexists with human-review assessment and
unestablished truth in the same joined certificate. -/
theorem evidence_gate_join1936_PARTIAL :
    canonicalJoinedCertificate1936.evidence.executionVerified =
        true ∧
      canonicalJoinedCertificate1936.evidence.citationIntegrity =
        true ∧
      canonicalJoinedCertificate1936.evidence.claimSupport = true ∧
      canonicalJoinedCertificate1936.evidence.assessment =
        Assessment.humanReview 1 ∧
      canonicalJoinedCertificate1936.evidence.factualTruthEstablished =
        false ∧
      canonicalJoinedCertificate1936.credentialValid = true ∧
      canonicalJoinedCertificate1936.ruleVersionExact = true ∧
      canonicalJoinedCertificate1936.decision =
        InstitutionalAccessControl.GateOutcome.approved ∧
      PrivacyGate.canonicalReceipt.disclosed = [] ∧
      PrivacyGate.ProofAppealValid InstitutionalAccessControl.canonicalGovernance
        InstitutionalAccessControl.recognitionGateSpec
        PrivacyGate.canonicalProofAppeal ∧
      canonicalClaim.statedValue ≠ correctAnswer1928 :=
  ⟨evidenceGroundedOutputCapstone1936_PARTIAL.2.1,
    evidenceGroundedOutputCapstone1936_PARTIAL.2.2.2.2.2.2.1,
    evidenceGroundedOutputCapstone1936_PARTIAL.2.2.2.2.2.2.2.1,
    evidenceGroundedOutputCapstone1936_PARTIAL.2.2.2.2.2.2.2.2.1,
    evidenceGroundedOutputCapstone1936_PARTIAL.2.2.2.2.2.2.2.2.2.1,
    by decide,
    PrivacyGate.privacyPreservingGateCapstone1912_PARTIAL.2.2.1,
    PrivacyGate.privacyPreservingGateCapstone1912_PARTIAL.1,
    PrivacyGate.privacyPreservingGateCapstone1912_PARTIAL.2.2.2.2.1,
    PrivacyGate.privacyPreservingGateCapstone1912_PARTIAL.2.2.2.2.2.1,
    evidenceGroundedOutputCapstone1936_PARTIAL.2.2.2.2.2.2.2.2.2.2⟩

/-- Witness (Test A) for the join: applying it, the joined
certificate's decision is the approved gate outcome while its
evidence assessment is human review -- the two statuses are read
off one object and neither is the other. -/
theorem witness_join1936 :
    canonicalJoinedCertificate1936.decision =
        InstitutionalAccessControl.GateOutcome.approved ∧
      canonicalJoinedCertificate1936.evidence.assessment =
        Assessment.humanReview 1 ∧
      canonicalJoinedCertificate1936.credentialValid = true ∧
      canonicalJoinedCertificate1936.ruleVersionExact = true :=
  ⟨evidence_gate_join1936_PARTIAL.2.2.2.2.2.2.2.1,
    evidence_gate_join1936_PARTIAL.2.2.2.1,
    evidence_gate_join1936_PARTIAL.2.2.2.2.2.1,
    evidence_gate_join1936_PARTIAL.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses: facility condition, and
exact rule version). The identical evidence trail and valid
credential do not compel approval: with the facility condition
dropped the decision is conditional, and under the wrong rule
version it pends (Stage 1912 `gate_capstone_leg_drop_NEGATIVE`,
composed), while every evidence status still verifies. The
decision leg is load-bearing and is not a function of the evidence
statuses. -/
theorem evidence_gate_join_drop_NEGATIVE :
    canonicalJoinedCertificate1936.evidence.executionVerified =
        true ∧
      canonicalJoinedCertificate1936.credentialValid = true ∧
      PrivacyGate.gateDecisionFromProof true true
          (PrivacyGate.proofValidFor PrivateEligibility.witnessCred)
          { PrivacyGate.canonicalPolicy with
            facilityAvailable := false } =
        InstitutionalAccessControl.GateOutcome.conditional ∧
      PrivacyGate.gateDecisionFromProof true
          (PrivacyGate.exactVersionCheck
            InstitutionalAccessControl.recognitionGateSpec
            PrivacyGate.canonicalProofRequest
            PrivateEligibility.witnessContext)
          (PrivacyGate.proofValidFor PrivateEligibility.witnessCred)
          PrivacyGate.canonicalPolicy =
        InstitutionalAccessControl.GateOutcome.pending :=
  ⟨evidence_gate_join1936_PARTIAL.1,
    evidence_gate_join1936_PARTIAL.2.2.2.2.2.1,
    PrivacyGate.gate_capstone_leg_drop_NEGATIVE.2.2.2.1,
    PrivacyGate.gate_capstone_leg_drop_NEGATIVE.2.2.1⟩

/-- Hollow audit (Test D) for the join: flipping only the facility
condition flips the decision from approved to conditional with the
evidence certificate unchanged, and flipping the claim value flips
claim support with the decision unchanged. No joined status is a
supplied verdict for another. -/
theorem evidence_gate_join_not_supplied_hollow :
    canonicalJoinedCertificate1936.decision =
        InstitutionalAccessControl.GateOutcome.approved ∧
      PrivacyGate.gateDecisionFromProof true true
          (PrivacyGate.proofValidFor PrivateEligibility.witnessCred)
          { PrivacyGate.canonicalPolicy with
            facilityAvailable := false } =
        InstitutionalAccessControl.GateOutcome.conditional ∧
      claimSupportedBy canonicalClaim canonicalSourceA ≠
        claimSupportedBy { canonicalClaim with statedValue := 6 }
          canonicalSourceA :=
  ⟨witness_join1936.1,
    evidence_gate_join_drop_NEGATIVE.2.2.1,
    certificate_not_supplied_hollow.2.1⟩

#print axioms VerifiableAI.evidence_gate_join1936_PARTIAL
#print axioms VerifiableAI.witness_join1936
#print axioms VerifiableAI.evidence_gate_join_drop_NEGATIVE
#print axioms VerifiableAI.evidence_gate_join_not_supplied_hollow
#print axioms VerifiableAI.evidenceGroundedOutputCapstone1936_PARTIAL
#print axioms VerifiableAI.evidence_trail_not_truth_NEGATIVE
#print axioms VerifiableAI.witness_1936

end VerifiableAI
