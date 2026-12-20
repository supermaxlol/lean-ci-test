/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EvidenceCorrection1838

/-!
# Independent review: nominal separation is not independence (Stage 1839)

Plan objective (Phase D): define review by an authority independent of
the original decision. The plan's Phase E warning governs the
definition: two nominally separate entities may be controlled by the
same parent or decision-making authority, so independence is defined
through an explicit governance relation -- each institution has an
ultimate controller -- and requires distinct institutions under
distinct ultimate control. Nominal separation (different institution
identities) is proved strictly weaker.

Salvage (audited): the superseded separation draft's nominal/effective
distinction and shared-funder NEGATIVE shape, rebuilt here with the
common-control relation the remap found missing, over Phase A
institutions and the Stage 1837 appeal. Its arbiter-incentive legs
(Stage 418) are not imported: incentive compatibility is not
independence of control.

Headline: on the canonical path the verifier institution reviews the
registry's decision independently, and the appeal route the trace
issued names that reviewer. Under common control the same nominally
separate pair is not independent.

Composition (exact): Stage 1837 `canonicalAppeal` /
`canonicalAppeal_wellFormed` / `witness_1837`, Phase A common
`canonical_institutions_distinct`.

**Status: PARTIAL.** Independence defined and separated from nominal
separation in-model; the governance relation is supplied, not derived
from ownership or appointment data (Phase E). Counts 0/2/10 unchanged.

-/

namespace InstitutionalAccessControl

/-- Governance structure: every institution has an ultimate controller.
An institution controlling itself is the un-captured case; two
institutions with the same ultimate controller are under common
control however separate their names. -/
structure Governance where
  controller : Institution → Institution

/-- Nominal separation: distinct institution identities only. -/
def NominallySeparated (reviewer decider : Institution) : Prop :=
  reviewer ≠ decider

/-- Independence of review: the reviewer is not the decider, neither
is the other's ultimate controller, and their ultimate controllers
differ -- no common parent or decision-making authority. -/
def IndependentOf (gov : Governance) (reviewer decider : Institution) :
    Prop :=
  reviewer ≠ decider ∧
    gov.controller reviewer ≠ gov.controller decider ∧
    reviewer ≠ gov.controller decider ∧
    decider ≠ gov.controller reviewer

/-- Canonical governance: registry, bank and verifier each control
themselves; no common parent on the common path. -/
def canonicalGovernance : Governance where
  controller i := i

/-- Captured governance: every institution answers to one parent,
institution 9, while keeping distinct identities. -/
def capturedGovernance : Governance where
  controller _i := ⟨9⟩

/-- Independence implies nominal separation, for any governance. -/
theorem independent_imp_nominal (gov : Governance)
    (reviewer decider : Institution)
    (h : IndependentOf gov reviewer decider) :
    NominallySeparated reviewer decider :=
  h.1

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the verifier
institution is independent of the registry decider under canonical
governance, composing Phase A institutional distinctness. -/
theorem canonical_reviewer_independent :
    IndependentOf canonicalGovernance verifierInst registry := by
  refine ⟨canonical_institutions_distinct.2.1.symm, ?_, ?_, ?_⟩ <;> decide

/-- A valid review assignment for an appeal: the appeal is well-formed,
the reviewer is independent of the deciding institution, and the
appeal route issued in the challenged trace names this reviewer --
independence attaches to the specific appeal, not to institutions in
the abstract. -/
def ValidReview (spec : GateSpec) (gov : Governance) (a : Appeal)
    (reviewer : Institution) : Prop :=
  AppealWellFormed spec a ∧
    IndependentOf gov reviewer spec.institution ∧
    ∃ route : AppealRoute,
      a.challenged.appealRoute = some route ∧ route.reviewer = reviewer

/-- Headline leg 2: the canonical appeal has a valid independent
review by the verifier institution, composing Stage 1837. -/
theorem canonical_valid_review :
    ValidReview recognitionGateSpec canonicalGovernance canonicalAppeal
      verifierInst :=
  ⟨canonicalAppeal_wellFormed, canonical_reviewer_independent,
    ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl⟩

/-- Witness: reviewer, decider and claimant are three distinct
parties on the common path, and the reviewer is not the financing
bank either. -/
theorem witness_1839 :
    ValidReview recognitionGateSpec canonicalGovernance canonicalAppeal
        verifierInst ∧
      verifierInst ≠ registry ∧ verifierInst ≠ bank ∧
      IndependentOf canonicalGovernance verifierInst bank :=
  ⟨canonical_valid_review, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- NEGATIVE (dropped hypothesis: distinct ultimate control). Under
captured governance the verifier and registry remain nominally
separate -- distinct identities -- but are not independent, because
one parent controls both. Nominal separation does not imply
independence; this is the plan's warning as a counterexample in the
same model. -/
theorem nominal_not_independent_NEGATIVE :
    NominallySeparated verifierInst registry ∧
      ¬ IndependentOf capturedGovernance verifierInst registry ∧
      ¬ ValidReview recognitionGateSpec capturedGovernance
          canonicalAppeal verifierInst := by
  refine ⟨(by decide : verifierInst ≠ registry), ?_, ?_⟩
  · intro h
    exact h.2.1 rfl
  · intro h
    exact h.2.1.2.1 rfl

/-- NEGATIVE (dropped hypothesis: reviewer distinct from decider).
Self-review is never independent, under any governance: the registry
reviewing its own decision fails the first leg outright. -/
theorem self_review_NEGATIVE (gov : Governance) :
    ¬ IndependentOf gov registry registry := by
  intro h
  exact h.1 rfl

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.independent_imp_nominal
#print axioms InstitutionalAccessControl.canonical_reviewer_independent
#print axioms InstitutionalAccessControl.canonical_valid_review
#print axioms InstitutionalAccessControl.witness_1839
#print axioms InstitutionalAccessControl.nominal_not_independent_NEGATIVE
#print axioms InstitutionalAccessControl.self_review_NEGATIVE
