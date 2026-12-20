/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AppealObject1837

/-!
# Evidence correction: correct inaccurate records, resubmit (Stage 1838)

Plan objective (Phase D): permit correction of inaccurate records and
resubmission of evidence. Correction is an operation on the Stage 1813
`Record` and Stage 1814 `EvidenceRecord` of the common path, and
resubmission is re-evaluation by the Stage 1818 gate: the corrected
evidence goes through the same `evaluate`, not a side channel that
approves by declaration. The superseded draft's scalar residual-error
arithmetic (at 1839) is dropped as the stage content -- it is Stage
1056 `AppealsCorrection.appeal_helps` territory and contains no record,
no correction and no resubmission; it is named in the overlap audit,
not re-derived.

Headline: correcting the erroneous stated quantity five to the
observed and physical twelve makes the record faithful (Stage 1813),
the corrected evidence is the canonical admissible evidence, and
resubmission through the same gate approves the claim the erroneous
evidence had denied.

Composition (exact): Stage 1820 `erroneousEvidence` /
`incorrect_rejection_record_error_case`, Stage 1813 `FaithfulRecord` /
`witness_1813`, Stage 1815 `admissibility_rule_dependent`, Stage 1818
`evaluate` / `witness_1818`, Stage 1837 `canonicalAppeal`.

**Status: PARTIAL.** Correction and resubmission proved in-model for
quantity error on the common path. Who may correct, correction of
other fields, and provenance of the correction itself are not
established. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Correct a record's stated quantity, preserving its identity,
observation link, event, recorder and recording time: correction
amends the inaccurate field, it does not fabricate a new record. -/
def correctRecord (r : Record) (q : Nat) : Record :=
  { r with statedQuantity := q }

/-- Correct an evidence record's stated quantity, preserving source,
event, scope, provenance, integrity, verification and rule context. -/
def correctEvidence (ev : EvidenceRecord) (q : Nat) : EvidenceRecord :=
  { ev with statedQuantity := q }

/-- Resubmission: the corrected evidence is decided by the same gate
evaluation as the original decision. -/
def resubmit (spec : GateSpec) (c : Claim) (ev : EvidenceRecord)
    (facilities : List Facility) (t : Time) : GateDecision :=
  evaluate spec c ev facilities t

/-- The erroneous record behind `erroneousEvidence`: the canonical
record with stated quantity five in place of the observed twelve. -/
def erroneousRecord : Record :=
  { canonicalRecord with statedQuantity := 5 }

/-- Correction preserves identity and provenance links: only the
stated quantity changes. -/
theorem correction_preserves_identity (r : Record) (ev : EvidenceRecord)
    (q : Nat) :
    (correctRecord r q).id = r.id ∧
      (correctRecord r q).observationId = r.observationId ∧
      (correctRecord r q).event = r.event ∧
      (correctEvidence ev q).source = ev.source ∧
      (correctEvidence ev q).provenance = ev.provenance ∧
      (correctEvidence ev q).recordId = ev.recordId :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): correcting
the erroneous record to twelve recovers exactly the canonical record,
which is faithful against the observation and the physical condition
(Stage 1813 witness), while the erroneous record is not faithful. -/
theorem correction_recovers_faithful_record :
    correctRecord erroneousRecord 12 = canonicalRecord ∧
      FaithfulRecord canonicalWorld canonicalObservation
        (correctRecord erroneousRecord 12) ∧
      ¬ FaithfulRecord canonicalWorld canonicalObservation
        erroneousRecord := by
  refine ⟨rfl, witness_1813.2.2.1, ?_⟩
  intro h
  exact absurd h.2.2.2.1 (by decide)

/-- Headline leg 2: correcting the erroneous evidence to twelve
recovers exactly the canonical evidence, admissible under rulebook V1
(Stage 1815), and resubmission through the same gate approves --
composing Stage 1818's approved witness. The original erroneous
evidence denied the same claim at the same gate (Stage 1820). -/
theorem correction_resubmission_approves :
    correctEvidence erroneousEvidence 12 = canonicalEvidence ∧
      Admissible (correctEvidence erroneousEvidence 12) rulebookV1 10 ∧
      (resubmit recognitionGateSpec herdClaim
        (correctEvidence erroneousEvidence 12) [] 10).outcome
          = GateOutcome.approved ∧
      canonicalAppeal.challenged.outcome = GateOutcome.denied := by
  refine ⟨rfl, admissibility_rule_dependent.1, witness_1818.1,
    incorrect_rejection_record_error_case.2.2.2.2.2.1⟩

/-- General sufficient condition, so correction is not a canonical-path
coincidence: resubmitted evidence that is in scope, verified, intact,
admissible and states at least the claimed quantity is approved by a
non-financing gate. Approval is computed by `evaluate` from these
legs, not supplied. -/
theorem resubmit_approved_of_legs (spec : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time)
    (hscope : ev.scope = spec.rulebook.requiredScope)
    (hver : ev.verification = VerificationStatus.verified)
    (hint : ev.integrity = IntegrityStatus.intact)
    (hadm : Admissible ev spec.rulebook t)
    (hq : c.quantity ≤ ev.statedQuantity)
    (hfin : spec.action ≠ Action.financing) :
    (resubmit spec c ev facilities t).outcome = GateOutcome.approved := by
  have hadmBool : admissibleBool ev spec.rulebook t = true :=
    (admissibleBool_iff ev spec.rulebook t).2 hadm
  have hq' : ¬ ev.statedQuantity < c.quantity := Nat.not_lt.mpr hq
  simp [resubmit, evaluate, hscope, hver, hint, hadmBool, hq', hfin]

/-- Witness: the canonical appeal's factual ground is answered by a
correction and resubmission on the same claim, gate and rulebook. -/
theorem witness_1838 :
    AppealWellFormed recognitionGateSpec canonicalAppeal ∧
      FactualAppeal canonicalAppeal ∧
      (resubmit recognitionGateSpec canonicalAppeal.challenged.claim
        (correctEvidence erroneousEvidence 12) [] 10).outcome
          = GateOutcome.approved ∧
      (resubmit recognitionGateSpec herdClaim
        (correctEvidence erroneousEvidence 12) [] 10).claim = herdClaim :=
  ⟨canonicalAppeal_wellFormed,
    canonicalAppeal_challenges_incorrect_denial.1,
    correction_resubmission_approves.2.2.1, rfl⟩

/-- NEGATIVE (dropped hypothesis: the correction itself). Resubmitting
the uncorrected erroneous evidence, or a correction that still states
less than the claimed twelve, is denied again by the same gate:
resubmission without correction changes nothing. -/
theorem uncorrected_resubmission_NEGATIVE :
    (resubmit recognitionGateSpec herdClaim erroneousEvidence [] 10).outcome
        = GateOutcome.denied ∧
      (resubmit recognitionGateSpec herdClaim
        (correctEvidence erroneousEvidence 7) [] 10).outcome
          = GateOutcome.denied := by
  refine ⟨incorrect_rejection_record_error_case.2.2.2.2.2.1, by decide⟩

/-- NEGATIVE (dropped hypothesis: admissibility of the corrected
evidence). Correcting the quantity does not waive admissibility:
under the stricter rulebook V2 the corrected canonical evidence is
outside the filing window and resubmission is denied on the
admissibility leg (Stage 1820 insufficient-evidence case). -/
theorem inadmissible_correction_NEGATIVE :
    ¬ Admissible (correctEvidence erroneousEvidence 12) rulebookV2 10 ∧
      (resubmit recognitionGateSpecV2 herdClaim
        (correctEvidence erroneousEvidence 12) [] 10).outcome
          = GateOutcome.denied :=
  ⟨admissibility_rule_dependent.2.1, insufficient_evidence_case.2.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.correction_preserves_identity
#print axioms InstitutionalAccessControl.correction_recovers_faithful_record
#print axioms InstitutionalAccessControl.correction_resubmission_approves
#print axioms InstitutionalAccessControl.resubmit_approved_of_legs
#print axioms InstitutionalAccessControl.witness_1838
#print axioms InstitutionalAccessControl.uncorrected_resubmission_NEGATIVE
#print axioms InstitutionalAccessControl.inadmissible_correction_NEGATIVE
