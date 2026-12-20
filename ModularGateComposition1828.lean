/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import InstitutionalDataBoundary1827

/-!
# Modular gate composition: multiple gates, separate data and rules,
one common path (Stage 1828)

Plan objective (Phase B): compose multiple institutional gate instances
with separate data and rules. On the one common path the registry
recognition gate approves, the bank financing gate is conditional, the
bank classifier finds the farmer ineligible and the employer eligible --
four mandate-relative results about one actor, coexisting without a
universal score. Each composed leg carries its own data projection
(1824), access boundary (1827), rule version and complete trace (1818);
changing one leg's inputs does not rewrite another leg. Series and
parallel outcome composition are defined for Phase C pathways.

Headline: the composed canonical tuple holds together; series approval
requires both gates approved, parallel approval requires either;
component independence holds definitionally and is exhibited on outcomes.

Composition (exact): Stage 1820 `valid_recognition_case`; Stage 1821
`witness_1821`; Stage 1823 `modular_classification_differs`,
`no_universal_classification`; Stage 1827
`data_boundary_no_cross_purpose`; Stage 1818 `evaluate_trace_complete`.
Salvage: series/parallel composition idea of the superseded
`GateComposition1822`, rebuilt over five outcomes with separate
data/rules per remap; rights/finance juxtaposition legs dropped.

**Status: PARTIAL.** Two gates and two classifiers composed on one path;
gate networks, sequential/alternative pathways and bottlenecks are
Phase C (1829-1836). Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Series composition of outcomes: the first non-approved outcome is the
series result; approval requires every gate approved. Conditional stays
conditional -- series composition does not collapse it to denial. -/
def seriesOutcome (a b : GateOutcome) : GateOutcome :=
  if a = GateOutcome.approved then b else a

/-- Parallel composition: approval by either gate approves the parallel
path; otherwise the second gate's outcome stands. -/
def parallelOutcome (a b : GateOutcome) : GateOutcome :=
  if a = GateOutcome.approved then GateOutcome.approved else b

/-- Series approval exactly when both gates approve. -/
theorem series_approved_iff (a b : GateOutcome) :
    seriesOutcome a b = GateOutcome.approved ↔
      a = GateOutcome.approved ∧ b = GateOutcome.approved := by
  cases a <;> cases b <;> simp [seriesOutcome]

/-- Parallel approval exactly when either gate approves. -/
theorem parallel_approved_iff (a b : GateOutcome) :
    parallelOutcome a b = GateOutcome.approved ↔
      a = GateOutcome.approved ∨ b = GateOutcome.approved := by
  cases a <;> cases b <;> simp [parallelOutcome]

/-- Compose two gate decisions over the same claim and evidence, each
gate with its own facilities input, rulebook and trace. -/
def composeDecisions (spec₁ spec₂ : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities₁ facilities₂ : List Facility)
    (t : Time) : GateDecision × GateDecision :=
  (evaluate spec₁ c ev facilities₁ t, evaluate spec₂ c ev facilities₂ t)

/-- Component independence: the first leg does not depend on the second
leg's facilities input, and conversely. Modularity is structural, and
the witness below exhibits it on actual outcomes. -/
theorem compose_components_independent (spec₁ spec₂ : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (f₁ f₂ f₂' : List Facility) (t : Time) :
    (composeDecisions spec₁ spec₂ c ev f₁ f₂ t).1 =
      (composeDecisions spec₁ spec₂ c ev f₁ f₂' t).1 :=
  rfl

/-- Headline (PARTIAL as a stage, proved in-model): the composed system
on one common path. Recognition approved with rights and no financing
(1820), financing conditional (1821), bank ineligible and employer
eligible (1823), health data outside the lending boundary (1827), both
traces complete under their own rule versions (1818), series result
conditional and parallel result approved. Separate data, separate
rules, one actor, one claim. -/
theorem modular_composition_canonical :
    (composeDecisions recognitionGateSpec financingGateSpec herdClaim
        canonicalEvidence [] [] 10).1.outcome = GateOutcome.approved ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
        canonicalEvidence [] [] 10).2.outcome = GateOutcome.conditional ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      bankClassifier.classify farmerData = Classification.ineligible ∧
      employerClassifier.classify farmerData = Classification.eligible ∧
      ¬ CanAccess bank DataField.health Purpose.lending ∧
      TraceComplete recognitionGateSpec
        (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).1 ∧
      TraceComplete financingGateSpec
        (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).2 ∧
      seriesOutcome GateOutcome.approved GateOutcome.conditional =
        GateOutcome.conditional ∧
      parallelOutcome GateOutcome.approved GateOutcome.conditional =
        GateOutcome.approved :=
  ⟨witness_1818.1, witness_1818.2.2.1, valid_recognition_case.1,
    valid_recognition_case.2.2.2.2.2.2.2,
    modular_classification_differs.1, modular_classification_differs.2.1,
    data_boundary_no_cross_purpose.1,
    (evaluate_trace_complete recognitionGateSpec herdClaim canonicalEvidence
      [] 10).1,
    (evaluate_trace_complete financingGateSpec herdClaim canonicalEvidence
      [] 10).1,
    rfl, rfl⟩

/-- Witness: granting a financing facility moves only the financing leg
to approved; the recognition leg and the classifications are unchanged.
One leg's input change does not rewrite the composed system. -/
theorem witness_1828 :
    (composeDecisions recognitionGateSpec financingGateSpec herdClaim
        canonicalEvidence [] [⟨bank, herdClaim, 6⟩] 10).2.outcome =
      GateOutcome.approved ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
        canonicalEvidence [] [⟨bank, herdClaim, 6⟩] 10).1.outcome =
      GateOutcome.approved ∧
      bankClassifier.classify farmerData = Classification.ineligible ∧
      employerClassifier.classify farmerData = Classification.eligible := by
  refine ⟨by decide, witness_1818.1, modular_classification_differs.1,
    modular_classification_differs.2.1⟩

/-- NEGATIVE (dropped hypothesis: modular separation). Collapse the
composed system to one universal classification and it cannot represent
the bank and employer legs simultaneously (Stage 1823
`no_universal_classification`); collapse outcomes to Boolean and series
conditional becomes indistinguishable from series denial. Separation of
data, rules and outcomes is load-bearing. -/
theorem separation_drop_NEGATIVE :
    (¬ ∃ universal : ActorData → Classification,
        universal farmerData = bankClassifier.classify farmerData ∧
          universal farmerData = employerClassifier.classify farmerData) ∧
      collapseOutcome (seriesOutcome GateOutcome.approved
          GateOutcome.conditional) =
        collapseOutcome (seriesOutcome GateOutcome.approved
          GateOutcome.denied) ∧
      seriesOutcome GateOutcome.approved GateOutcome.conditional ≠
        seriesOutcome GateOutcome.approved GateOutcome.denied :=
  ⟨no_universal_classification, rfl, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.series_approved_iff
#print axioms InstitutionalAccessControl.parallel_approved_iff
#print axioms InstitutionalAccessControl.compose_components_independent
#print axioms InstitutionalAccessControl.modular_composition_canonical
#print axioms InstitutionalAccessControl.witness_1828
#print axioms InstitutionalAccessControl.separation_drop_NEGATIVE
