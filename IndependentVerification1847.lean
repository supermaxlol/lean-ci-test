/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import SeparationOfAuthority1846

/-!
# Independent verification: independent of the originator (Stage 1847)

Plan objective (Phase E): establish conditions for evidence
verification independent of the originating decision-maker. Verified
status alone (Stage 1814) says a verifier checked; it does not say
the verifier was anyone other than the originator, held the
verification power in the Stage 1845 matrix, or stood outside the
originator's ultimate control (Stage 1839).

Independent verification here conjoins: a named verifier, verified
status, the verifier holds `Power.verification` in the matrix, the
verifier is `IndependentOf` the evidence's provenance origin, and
the verifier is not in the provenance chain. On the common path the
canonical evidence (origin registry, verifier the verifier
institution) satisfies all five; self-verification and common-control
verification each fail, although the evidence still reads "verified"
in both counterexamples -- nominal verification is not independent
verification.

Salvage (audited, 0 keep as-is): self-audit collapse shape of the
superseded audit draft, rebuilt for evidence verification; audit and
verification are different powers and are not identified.

Composition (exact): Stage 1814 `canonicalEvidence` /
`witness_1814`, Stage 1839 `IndependentOf` /
`canonical_reviewer_independent`, Stage 1845 `Controls`, Stage 1846
`canonical_separation`.

**Status: PARTIAL.** Independence conditions proved in-model over
supplied provenance and governance; how verification is performed and
whether it reaches truth remain open (Stage 1814 limit stands).
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Independent verification of an evidence item under a governance
structure and authority matrix: named verifier, verified status,
verification power held, independence from the provenance origin,
and absence from the provenance chain. -/
def IndependentVerification (gov : Governance) (m : AuthorityMatrix)
    (ev : EvidenceRecord) : Prop :=
  ∃ v : Institution,
    ev.verifier = some v ∧
      ev.verification = VerificationStatus.verified ∧
      Controls m v Power.verification ∧
      IndependentOf gov v ev.provenance.origin ∧
      v ∉ ev.provenance.chain

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
evidence is independently verified -- origin registry, verifier the
verifier institution, which holds verification and appeal but not
recognition, under canonical governance. Sound provenance (Stage
1814) and independent verification are exhibited together and are
different claims. -/
theorem canonical_independent_verification :
    IndependentVerification canonicalGovernance canonicalMatrix
        canonicalEvidence ∧
      canonicalEvidence.provenance.origin = registry ∧
      canonicalEvidence.verifier = some verifierInst ∧
      ProvenanceSound canonicalEvidence canonicalRecord ∧
      ¬ Controls canonicalMatrix registry Power.verification := by
  refine ⟨⟨verifierInst, rfl, rfl, by decide, ?_, by decide⟩, rfl, rfl,
    witness_1814.1, by decide⟩
  exact canonical_reviewer_independent

/-- Independent verification implies the verifier differs from the
originator, generally: independence (Stage 1839) already contains
distinctness, so self-verification can never satisfy the definition
under any governance or matrix. -/
theorem independent_verification_not_self (gov : Governance)
    (m : AuthorityMatrix) (ev : EvidenceRecord)
    (h : IndependentVerification gov m ev) :
    ∃ v : Institution, ev.verifier = some v ∧
      v ≠ ev.provenance.origin := by
  obtain ⟨v, hv, -, -, hindep, -⟩ := h
  exact ⟨v, hv, hindep.1⟩

/-- Witness: independent verification on the common path feeds the
admissibility and recognition legs -- the same evidence is admissible
under rulebook V1 and the recognition gate approves, with the
verifier separated from the recognizer by Stage 1846. -/
theorem witness_1847 :
    IndependentVerification canonicalGovernance canonicalMatrix
        canonicalEvidence ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved ∧
      NominallySeparatedMatrix canonicalMatrix :=
  ⟨canonical_independent_verification.1, admissibility_rule_dependent.1,
    modular_composition_canonical.1, canonical_separation.1⟩

/-- Self-verified variant: identical evidence, verifier replaced by
the originating registry. Status still reads verified. -/
def selfVerifiedEvidence : EvidenceRecord :=
  { canonicalEvidence with verifier := some registry }

/-- NEGATIVE (dropped hypotheses: independence, then distinct ultimate
control). Self-verified evidence is not independently verified --
the registry holds no verification power and is not independent of
itself. And the genuinely distinct verifier under captured
governance is not independent either, although nominally separate
and still holding the verification power: nominal difference is not
independence, for verification exactly as for review (Stage 1839). -/
theorem nominal_verification_not_independent_NEGATIVE :
    selfVerifiedEvidence.verification = VerificationStatus.verified ∧
      ¬ IndependentVerification canonicalGovernance canonicalMatrix
          selfVerifiedEvidence ∧
      NominallySeparated verifierInst registry ∧
      Controls canonicalMatrix verifierInst Power.verification ∧
      ¬ IndependentVerification capturedGovernance canonicalMatrix
          canonicalEvidence := by
  refine ⟨rfl, ?_, nominal_not_independent_NEGATIVE.1, by decide, ?_⟩
  · rintro ⟨v, hv, -, hcontrols, hindep, -⟩
    simp [selfVerifiedEvidence] at hv
    subst hv
    exact (by decide : ¬ Controls canonicalMatrix registry
      Power.verification) hcontrols
  · rintro ⟨v, hv, -, -, hindep, -⟩
    simp [canonicalEvidence, evidenceFromRecord] at hv
    subst hv
    exact hindep.2.1 rfl

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_independent_verification
#print axioms InstitutionalAccessControl.independent_verification_not_self
#print axioms InstitutionalAccessControl.witness_1847
#print axioms InstitutionalAccessControl.nominal_verification_not_independent_NEGATIVE
