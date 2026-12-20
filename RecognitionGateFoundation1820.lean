/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DecisionCorrectness1819

/-!
# Recognition and gate foundation: one complete witness path (Stage 1820)

Plan objective (Phase A capstone): compose Stages 1813-1819 into one
complete recognition-and-decision witness on a single common path --
same farmer, herd, event, claim family, evidence family, rulebooks and
gates throughout. Required witnesses, all exhibited:

1. Valid recognition: event exists, observed, recorded, admissible
   evidence, recognized claim with rights attached, gate approved, all
   four correctness notions hold, financing still not authorized.
2. Valid rejection: claim of twenty head against twelve evidenced and
   twelve in the world; denied, factually and rule-relative correct.
3. Rejected with insufficient evidence: true claim, evidence outside
   the stricter rulebook's window; denied on the admissibility leg.
4. Incorrect rejection from a demonstrable record error: true claim of
   twelve, record/evidence stating five; denied, rule-relative correct
   on the erroneous evidence, factually incorrect, error exhibited
   against the physical condition and the original observation. This is
   the case Phase D appeals must be able to reverse.

No viability, appeal, separation or feedback claim is made here; those
are Phases D-G. Composition (exact): `witness_1813`..`witness_1819`
lineage via `witness_1816`, `witness_1817`, `witness_1818`,
`witness_1819`, `evaluate_correctness_profile`,
`admissibility_rule_dependent`, `recognition_not_financing`.
Salvage: none from the superseded 1820 draft (institutional viability,
Phase G); preservation-by-induction shape not used here.

**Status: PARTIAL.** The foundation composition is proved in-model on
the canonical path. Material/epistemic validity of the canonical
objects, normative legitimacy of the rulebooks, and every later phase
remain open. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Gate specification under the stricter rulebook V2, for the
insufficient-evidence case: same gate and action, tighter window. -/
def recognitionGateSpecV2 : GateSpec :=
  ⟨recognitionGate, registry, rulebookV2, Action.ownershipRecognition⟩

/-- Overstated claim variant: twenty head, same event and claimant. -/
def overstatedClaim : Claim := { herdClaim with quantity := 20 }

/-- Erroneous evidence variant: stated quantity five, from a record that
misstated the canonical observation's twelve. Every admissibility leg
still holds; only the quantity is wrong. -/
def erroneousEvidence : EvidenceRecord :=
  { canonicalEvidence with statedQuantity := 5 }

/-- Case 1, valid recognition: the whole pipeline on the canonical
path, composing Stages 1816-1819, with financing still unauthorized
(Stage 1817) -- recognition and approval of ownership do not create a
facility. -/
theorem valid_recognition_case :
    RecognizedClaim herdClaim rulebookV1 10 ∧
      (rightsOf herdClaim).owner = farmer ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved ∧
      FactualCorrect canonicalWorld
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) ∧
      EvidentiaryCorrect recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
        canonicalEvidence 10 ∧
      ProceduralCorrect recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) 10 ∧
      RuleRelativeCorrect recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
        canonicalEvidence [] 10 ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨witness_1817.1, witness_1817.2.1, witness_1818.1, witness_1819.1,
    witness_1819.2.1, witness_1819.2.2.1, witness_1819.2.2.2,
    recognition_not_financing.2⟩

/-- Case 2, valid rejection: twenty claimed, twelve evidenced, twelve in
the world. Denied on quantity shortfall; the claim as stated is not
true, so the denial is factually correct, and rule-relative correct. -/
theorem valid_rejection_case :
    (evaluate recognitionGateSpec overstatedClaim canonicalEvidence []
        10).outcome = GateOutcome.denied ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim ∧
      FactualCorrect canonicalWorld
        (evaluate recognitionGateSpec overstatedClaim canonicalEvidence []
          10) ∧
      RuleRelativeCorrect recognitionGateSpec
        (evaluate recognitionGateSpec overstatedClaim canonicalEvidence []
          10) canonicalEvidence [] 10 := by
  have hdenied : (evaluate recognitionGateSpec overstatedClaim
      canonicalEvidence [] 10).outcome = GateOutcome.denied := by decide
  refine ⟨hdenied, ?_, ⟨fun h => absurd h (by rw [hdenied]; decide),
    fun _ => ?_⟩,
    (evaluate_correctness_profile recognitionGateSpec overstatedClaim
      canonicalEvidence [] 10).2.1⟩ <;>
    · rintro ⟨-, q, hq, hle⟩
      simp only [overstatedClaim, evaluate_claim] at hq hle
      rw [show conditionQuantity canonicalWorld herdClaim.asset = some 12
        from rfl] at hq
      injection hq with hq'
      subst hq'
      simp at hle

/-- Case 3, rejected with insufficient evidence: the canonical claim is
true, but under rulebook V2 the canonical evidence is outside the
filing window, so the gate denies on the admissibility leg. The
rejection says something about the evidence, not about the herd. -/
theorem insufficient_evidence_case :
    ClaimTrue canonicalWorld herdClaim ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 ∧
      (evaluate recognitionGateSpecV2 herdClaim canonicalEvidence []
          10).outcome = GateOutcome.denied ∧
      (evaluate recognitionGateSpecV2 herdClaim canonicalEvidence []
          10).reasons = [Reason.inadmissibleEvidence] := by
  refine ⟨claimTrue_canonical,
    admissibility_rule_dependent.2.1, by decide, by decide⟩

/-- Case 4, incorrect rejection from a demonstrable record error: the
claim of twelve is true and the observation reported twelve, but the
record/evidence states five, so the gate denies on quantity shortfall.
Rule-relative correct on the erroneous evidence, factually incorrect,
and the error is exhibited against both the physical condition and the
observation. -/
theorem incorrect_rejection_record_error_case :
    ClaimTrue canonicalWorld herdClaim ∧
      canonicalObservation.reportedQuantity = 12 ∧
      erroneousEvidence.statedQuantity = 5 ∧
      conditionQuantity canonicalWorld herd ≠
        some erroneousEvidence.statedQuantity ∧
      Admissible erroneousEvidence rulebookV1 10 ∧
      (evaluate recognitionGateSpec herdClaim erroneousEvidence []
          10).outcome = GateOutcome.denied ∧
      RuleRelativeCorrect recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim erroneousEvidence [] 10)
        erroneousEvidence [] 10 ∧
      ¬ FactualCorrect canonicalWorld
        (evaluate recognitionGateSpec herdClaim erroneousEvidence [] 10) := by
  have hdenied : (evaluate recognitionGateSpec herdClaim erroneousEvidence
      [] 10).outcome = GateOutcome.denied := by decide
  refine ⟨claimTrue_canonical,
    rfl, rfl, by decide, admissibility_rule_dependent.1, hdenied,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      erroneousEvidence [] 10).2.1, ?_⟩
  intro hfact
  exact hfact.2 hdenied (by rw [evaluate_claim]; exact claimTrue_canonical)

/-- Headline (PARTIAL as a stage, proved in-model): the four required
foundation cases hold together on the one common path. -/
theorem recognition_gate_foundation_PARTIAL :
    (RecognizedClaim herdClaim rulebookV1 10 ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved ∧
      ¬ FinancingAuthorized [] herdClaim) ∧
    ((evaluate recognitionGateSpec overstatedClaim canonicalEvidence []
        10).outcome = GateOutcome.denied ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim) ∧
    (ClaimTrue canonicalWorld herdClaim ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 ∧
      (evaluate recognitionGateSpecV2 herdClaim canonicalEvidence []
          10).outcome = GateOutcome.denied) ∧
    (ClaimTrue canonicalWorld herdClaim ∧
      conditionQuantity canonicalWorld herd ≠
        some erroneousEvidence.statedQuantity ∧
      (evaluate recognitionGateSpec herdClaim erroneousEvidence []
          10).outcome = GateOutcome.denied ∧
      ¬ FactualCorrect canonicalWorld
        (evaluate recognitionGateSpec herdClaim erroneousEvidence [] 10)) :=
  ⟨⟨valid_recognition_case.1, valid_recognition_case.2.2.1,
      valid_recognition_case.2.2.2.2.2.2.2⟩,
    ⟨valid_rejection_case.1, valid_rejection_case.2.1⟩,
    ⟨insufficient_evidence_case.1, insufficient_evidence_case.2.1,
      insufficient_evidence_case.2.2.1⟩,
    ⟨incorrect_rejection_record_error_case.1,
      incorrect_rejection_record_error_case.2.2.2.1,
      incorrect_rejection_record_error_case.2.2.2.2.2.1,
      incorrect_rejection_record_error_case.2.2.2.2.2.2.2⟩⟩

/-- Witness: the headline applied, with the trace of the valid
recognition decision complete (Stage 1818) -- the foundation case is
auditable, not just approved. -/
theorem witness_1820 :
    TraceComplete recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence []
          10).evidenceUsed = [⟨1⟩] ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence []
          10).ruleVersion = ruleV1 :=
  ⟨(evaluate_trace_complete recognitionGateSpec herdClaim canonicalEvidence
      [] 10).1,
    (evaluate_trace_complete recognitionGateSpec herdClaim canonicalEvidence
      [] 10).2,
    rfl⟩

/-- Lax outcome with the admissibility leg dropped: quantity alone
decides. -/
def laxOutcome (c : Claim) (ev : EvidenceRecord) : GateOutcome :=
  if ev.statedQuantity < c.quantity then GateOutcome.denied
  else GateOutcome.approved

/-- NEGATIVE (dropped hypothesis: admissibility). Drop the admissibility
leg from evaluation and the insufficient-evidence case is approved:
expired-window evidence under V2 would carry the claim. Same model,
same case 3 inputs, one leg dropped. -/
theorem admissibility_leg_drop_NEGATIVE :
    laxOutcome herdClaim canonicalEvidence = GateOutcome.approved ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 ∧
      (evaluate recognitionGateSpecV2 herdClaim canonicalEvidence []
          10).outcome = GateOutcome.denied :=
  ⟨by decide, admissibility_rule_dependent.2.1,
    insufficient_evidence_case.2.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.valid_recognition_case
#print axioms InstitutionalAccessControl.valid_rejection_case
#print axioms InstitutionalAccessControl.insufficient_evidence_case
#print axioms InstitutionalAccessControl.incorrect_rejection_record_error_case
#print axioms InstitutionalAccessControl.recognition_gate_foundation_PARTIAL
#print axioms InstitutionalAccessControl.witness_1820
#print axioms InstitutionalAccessControl.admissibility_leg_drop_NEGATIVE
