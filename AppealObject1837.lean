/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RecognitionGateFoundation1820

/-!
# Appeal object: grounds, claimant, decision under challenge (Stage 1837)

Plan objective (Phase D): define an appeal, its grounds, claimant and
decision under challenge. Grounds distinguish factual appeals (the
underlying information is wrong) from procedural and rule-application
appeals (the institution applied the incorrect procedure or rule).
The challenged decision is the Stage 1818 `GateDecision` trace itself,
not a second trace type: the superseded draft's local `DecisionTrace` /
`AppealRecord` / `Standing` are dropped as duplicates of the Phase A
trace and claim claimant, and only the standing idea is salvaged,
rebuilt as `AppealWellFormed` over Phase A types.

Headline: the Stage 1820 incorrect rejection (true claim of twelve,
erroneous evidence stating five, denied) carries a well-formed factual
appeal by the claim's claimant, filed after the decision, naming the
appeal route the trace issued.

Composition (exact): Stage 1820
`incorrect_rejection_record_error_case`, Stage 1818
`evaluate_trace_complete`, Stage 1819 `ClaimTrue` / `FactualCorrect`
through the 1820 case.

**Status: PARTIAL.** Appeal object and standing proved in-model on the
common path. Correction, independence, outcomes, timeliness and
disclosure are Stages 1838-1842; no meaningful-appeal claim yet.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.

-/

namespace InstitutionalAccessControl

/-- Grounds of appeal. Factual: the underlying information is wrong.
Procedural: the valid procedure was not followed. Rule-application:
the incorrect rule, or the rule incorrectly, was applied. The three
are not interchangeable: a factual ground is answered by correction
(Stage 1838), a procedural or rule ground by re-decision under the
correct procedure or rule. -/
inductive AppealGround where
  | factual
  | procedural
  | ruleApplication
  deriving DecidableEq, Repr

/-- An appeal: identifier, claimant, the challenged decision trace,
grounds, and filing time. -/
structure Appeal where
  id : AppealId
  claimant : Actor
  challenged : GateDecision
  grounds : List AppealGround
  filedAt : Time
  deriving DecidableEq, Repr

/-- A well-formed appeal under a gate specification: the claimant is
the challenged claim's claimant (standing), at least one ground is
stated, filing is not before the decision, the challenged trace is
complete (Stage 1818), and the trace's issued appeal route names this
appeal. -/
def AppealWellFormed (spec : GateSpec) (a : Appeal) : Prop :=
  a.claimant = a.challenged.claim.claimant ∧
    a.grounds ≠ [] ∧
    a.challenged.decidedAt ≤ a.filedAt ∧
    TraceComplete spec a.challenged ∧
    ∃ route : AppealRoute,
      a.challenged.appealRoute = some route ∧ route.appealId = a.id

/-- The appeal is a factual appeal: a factual ground is stated. -/
def FactualAppeal (a : Appeal) : Prop :=
  AppealGround.factual ∈ a.grounds

/-- The appeal is a procedural or rule-application appeal. -/
def ProceduralAppeal (a : Appeal) : Prop :=
  AppealGround.procedural ∈ a.grounds ∨
    AppealGround.ruleApplication ∈ a.grounds

/-- Canonical appeal on the common path: the farmer appeals the Stage
1820 incorrect rejection (erroneous evidence stating five against a
true claim of twelve) on factual grounds, filed at time 12 against a
decision at time 10 whose trace issued appeal route 1. -/
def canonicalAppeal : Appeal :=
  ⟨⟨1⟩, farmer,
    evaluate recognitionGateSpec herdClaim erroneousEvidence [] 10,
    [AppealGround.factual], 12⟩

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the canonical
appeal is well-formed, composing Stage 1818 trace completeness. -/
theorem canonicalAppeal_wellFormed :
    AppealWellFormed recognitionGateSpec canonicalAppeal := by
  refine ⟨rfl, by simp [canonicalAppeal], by decide,
    (evaluate_trace_complete recognitionGateSpec herdClaim
      erroneousEvidence [] 10).1, ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl⟩

/-- Headline leg 2: the canonical appeal challenges a factually
incorrect denial of a true claim, composing Stage 1820's incorrect
rejection case. This is the denial Phase D must be able to reverse;
an appeal object that could only challenge correct decisions would
not test contestability. -/
theorem canonicalAppeal_challenges_incorrect_denial :
    FactualAppeal canonicalAppeal ∧
      canonicalAppeal.challenged.outcome = GateOutcome.denied ∧
      ClaimTrue canonicalWorld herdClaim ∧
      ¬ FactualCorrect canonicalWorld canonicalAppeal.challenged ∧
      canonicalAppeal.challenged.reasons = [Reason.quantityShortfall] := by
  refine ⟨by simp [FactualAppeal, canonicalAppeal],
    incorrect_rejection_record_error_case.2.2.2.2.2.1,
    incorrect_rejection_record_error_case.1,
    incorrect_rejection_record_error_case.2.2.2.2.2.2.2, by decide⟩

/-- Factual and procedural grounds are distinct routes: the canonical
appeal is factual and not procedural, and the same challenged decision
with a procedural ground is procedural and not factual, and equally
well-formed. Ground classification is content, not decoration. -/
theorem grounds_distinct :
    FactualAppeal canonicalAppeal ∧ ¬ ProceduralAppeal canonicalAppeal ∧
      ProceduralAppeal
        { canonicalAppeal with grounds := [AppealGround.procedural] } ∧
      ¬ FactualAppeal
        { canonicalAppeal with grounds := [AppealGround.procedural] } ∧
      AppealWellFormed recognitionGateSpec
        { canonicalAppeal with grounds := [AppealGround.procedural] } := by
  refine ⟨by simp [FactualAppeal, canonicalAppeal],
    by simp [ProceduralAppeal, canonicalAppeal],
    Or.inl (by simp), by simp [FactualAppeal], ?_⟩
  exact ⟨rfl, by simp, by decide, canonicalAppeal_wellFormed.2.2.2.1,
    canonicalAppeal_wellFormed.2.2.2.2⟩

/-- Witness: headline applied -- well-formed factual appeal, claimant
is the farmer, challenged claim is the canonical herd claim, route
reviewer is the verifier institution. -/
theorem witness_1837 :
    AppealWellFormed recognitionGateSpec canonicalAppeal ∧
      canonicalAppeal.claimant = farmer ∧
      canonicalAppeal.challenged.claim = herdClaim ∧
      ∃ route : AppealRoute,
        canonicalAppeal.challenged.appealRoute = some route ∧
          route.reviewer = verifierInst ∧ route.deadline = 40 :=
  ⟨canonicalAppeal_wellFormed, rfl, rfl,
    ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl, rfl⟩

/-- NEGATIVE (dropped hypothesis: standing). Same challenged decision,
same grounds, same filing time, but a claimant who is not the claim's
claimant: the appeal is not well-formed. Standing is a real leg, not
implied by the existence of a wrong decision. -/
theorem standing_drop_NEGATIVE :
    ¬ AppealWellFormed recognitionGateSpec
        { canonicalAppeal with claimant := ⟨99⟩ } ∧
      AppealWellFormed recognitionGateSpec canonicalAppeal := by
  refine ⟨?_, canonicalAppeal_wellFormed⟩
  intro h
  exact absurd h.1 (by decide)

/-- NEGATIVE (dropped hypothesis: stated grounds). An appeal stating
no ground is not well-formed even with standing and a complete trace:
there is nothing for a reviewer to answer. -/
theorem grounds_drop_NEGATIVE :
    ¬ AppealWellFormed recognitionGateSpec
      { canonicalAppeal with grounds := [] } := by
  intro h
  exact h.2.1 rfl

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonicalAppeal_wellFormed
#print axioms InstitutionalAccessControl.canonicalAppeal_challenges_incorrect_denial
#print axioms InstitutionalAccessControl.grounds_distinct
#print axioms InstitutionalAccessControl.witness_1837
#print axioms InstitutionalAccessControl.standing_drop_NEGATIVE
#print axioms InstitutionalAccessControl.grounds_drop_NEGATIVE
