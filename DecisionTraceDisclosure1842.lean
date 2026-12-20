/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AppealTimeliness1841

/-!
# Decision trace disclosure: reasons and evidence sufficient (Stage 1842)

Plan objective (Phase D): require sufficient reasons and evidence for
meaningful review. This stage was missing in the superseded drafts
(remap verdict) and is built new on the Stage 1818 trace: disclosure
is the claimant-facing content of the trace -- the reasons given, the
evidence relied upon identified, the governing rule version, the
procedure recorded, and the appeal route with reviewer and deadline.
Sufficiency is stated over the evidence actually used, so a trace
naming different evidence than the gate examined is not sufficient
disclosure however complete its shape.

Headline: every decision `evaluate` produces discloses sufficiently
for the evidence it examined, composing Stage 1818 trace completeness;
the canonical challenged denial discloses its quantity-shortfall
reason and the erroneous evidence it relied on, which is what makes
the factual ground answerable by correction (Stage 1838).

Composition (exact): Stage 1818 `evaluate_trace_complete` /
`TraceComplete`, Stage 1837 `canonicalAppeal`, Stage 1841 route
deadline.

**Status: PARTIAL.** Disclosure sufficiency proved in-model for
`evaluate` decisions; disclosure to parties other than the claimant,
redaction and data-boundary questions are Phase B/E material, not
claimed here. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Sufficient disclosure of a decision relative to the evidence the
gate examined: reasons are stated, the evidence relied upon is
identified as exactly that evidence, the governing rule version is
the gate's, the full procedure is recorded, and an appeal route is
disclosed. -/
def DisclosureSufficient (spec : GateSpec) (d : GateDecision)
    (ev : EvidenceRecord) : Prop :=
  d.reasons ≠ [] ∧
    d.evidenceUsed = [ev.source] ∧
    d.ruleVersion = spec.rulebook.version ∧
    ProcedureStep.evidenceExamined ∈ d.procedure ∧
    ProcedureStep.ruleVersionApplied ∈ d.procedure ∧
    ProcedureStep.reasonsRecorded ∈ d.procedure ∧
    ProcedureStep.appealRouteIssued ∈ d.procedure ∧
    ∃ route : AppealRoute,
      d.appealRoute = some route ∧ route.deadline = d.decidedAt + 30

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): every
decision `evaluate` produces discloses sufficiently for the evidence
examined, for arbitrary inputs, composing Stage 1818 trace
completeness and Stage 1841's route deadline. -/
theorem evaluate_disclosure_sufficient (spec : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time) :
    DisclosureSufficient spec (evaluate spec c ev facilities t) ev := by
  obtain ⟨htrace, hevidence⟩ :=
    evaluate_trace_complete spec c ev facilities t
  obtain ⟨route, hroute, hdeadline, -⟩ :=
    evaluate_route_deadline spec c ev facilities t
  exact ⟨htrace.2.1, hevidence, htrace.2.2.2.1, htrace.2.2.2.2.1,
    htrace.2.2.2.2.2.1, htrace.2.2.2.2.2.2.1, htrace.2.2.2.2.2.2.2.1,
    route, hroute, hdeadline⟩

/-- Disclosure sufficiency recovers trace completeness: the
claimant-facing content and the audit-facing trace are the same
record, with disclosure additionally pinning the evidence identity
and the route deadline. -/
theorem disclosure_imp_traceComplete (spec : GateSpec) (d : GateDecision)
    (ev : EvidenceRecord) (h : DisclosureSufficient spec d ev)
    (hgate : d.gate = spec.gate) :
    TraceComplete spec d := by
  refine ⟨hgate, h.1, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
  · rw [h.2.1]; simp
  · obtain ⟨route, hroute, -⟩ := h.2.2.2.2.2.2.2
    rw [hroute]; simp

/-- Headline leg 2: the canonical challenged denial discloses the
quantity-shortfall reason and identifies the erroneous evidence
relied upon under rule version 1 -- the claimant can see exactly what
to correct. -/
theorem canonical_disclosure :
    DisclosureSufficient recognitionGateSpec canonicalAppeal.challenged
        erroneousEvidence ∧
      canonicalAppeal.challenged.reasons = [Reason.quantityShortfall] ∧
      canonicalAppeal.challenged.evidenceUsed = [erroneousEvidence.source] ∧
      canonicalAppeal.challenged.ruleVersion = ruleV1 :=
  ⟨evaluate_disclosure_sufficient recognitionGateSpec herdClaim
      erroneousEvidence [] 10, by decide, rfl, rfl⟩

/-- Witness: disclosure, well-formed appeal and timely filing
together on the canonical path. -/
theorem witness_1842 :
    DisclosureSufficient recognitionGateSpec canonicalAppeal.challenged
        erroneousEvidence ∧
      AppealWellFormed recognitionGateSpec canonicalAppeal ∧
      TimelyAppeal canonicalAppeal 20 30 :=
  ⟨canonical_disclosure.1, canonicalAppeal_wellFormed,
    canonicalAppeal_timely⟩

/-- NEGATIVE (dropped hypothesis: disclosed reasons and evidence).
The same denial stripped of reasons, evidence identification and
appeal route has the same outcome and is not sufficient disclosure:
an outcome alone gives the claimant nothing to answer. -/
theorem stripped_trace_NEGATIVE :
    ({ canonicalAppeal.challenged with
        reasons := [], evidenceUsed := [], appealRoute := none }).outcome
        = GateOutcome.denied ∧
      ¬ DisclosureSufficient recognitionGateSpec
          { canonicalAppeal.challenged with
            reasons := [], evidenceUsed := [], appealRoute := none }
          erroneousEvidence := by
  refine ⟨incorrect_rejection_record_error_case.2.2.2.2.2.1, ?_⟩
  intro h
  exact h.1 rfl

/-- NEGATIVE (dropped hypothesis: evidence identity). Disclosure
naming different evidence than the gate examined is not sufficient
for the examined evidence, even with reasons and route intact: the
claimant would correct the wrong record. -/
theorem wrong_evidence_disclosure_NEGATIVE :
    ¬ DisclosureSufficient recognitionGateSpec
        canonicalAppeal.challenged
        { erroneousEvidence with source := ⟨2⟩ } := by
  intro h
  have h2 : canonicalAppeal.challenged.evidenceUsed = [⟨2⟩] := h.2.1
  rw [canonical_disclosure.2.2.1] at h2
  exact absurd h2 (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.evaluate_disclosure_sufficient
#print axioms InstitutionalAccessControl.disclosure_imp_traceComplete
#print axioms InstitutionalAccessControl.canonical_disclosure
#print axioms InstitutionalAccessControl.witness_1842
#print axioms InstitutionalAccessControl.stripped_trace_NEGATIVE
#print axioms InstitutionalAccessControl.wrong_evidence_disclosure_NEGATIVE
