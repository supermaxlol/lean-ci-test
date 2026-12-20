/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalGateCore1818

/-!
# Decision correctness: four notions that do not collapse (Stage 1819)

Plan objective (Phase A): distinguish factual, evidentiary, procedural
and rule-relative correctness.

1. Factual: does the decision match the modelled underlying fact?
2. Evidentiary: was admissible evidence used (for an approval)?
3. Procedural: was the valid procedure followed, trace complete?
4. Rule-relative: was the applicable rule correctly applied, i.e. is
   this the outcome `evaluate` produces on these inputs?

Normative legitimacy is a further question and is deliberately **not**
defined as a predicate here: Lean can prove correct application of
formal rules; it cannot establish the moral legitimacy of a supplied
rule. That absence is disclosed, not dressed as content.

Headline: the four notions are separable on the common path -- a
decision can be rule-relative, evidentiary and procedural correct yet
factually wrong (admissible evidence about an event that never
happened), and factually right yet procedurally invalid.

Composition (exact): Stage 1818 `evaluate`, `evaluate_trace_complete`,
`evaluate_approved_requires`; Stage 1815 `Admissible`; Stage 1813
`EventExists` / `conditionQuantity`; Stage 1814
`verified_intact_not_truth` is the same separation one step earlier.
Salvage: none from the superseded 1819 draft (feedback, Phase F).

**Status: PARTIAL.** Four-way separation proved in-model; normative
legitimacy OPEN and unformalised by design. Counts 0/2/10 unchanged.

-/

namespace InstitutionalAccessControl

/-- The claim as stated is materially true in the world: its event
happened and the physical quantity covers the claimed quantity. -/
def ClaimTrue (w : World) (c : Claim) : Prop :=
  EventExists w c.event ∧
    ∃ q, conditionQuantity w c.asset = some q ∧ c.quantity ≤ q

/-- Factual correctness: approval only of true claims, denial only of
claims that are not true as stated. Non-decisive outcomes make no
factual claim either way. -/
def FactualCorrect (w : World) (d : GateDecision) : Prop :=
  (d.outcome = GateOutcome.approved → ClaimTrue w d.claim) ∧
    (d.outcome = GateOutcome.denied → ¬ ClaimTrue w d.claim)


theorem evaluate_claim (spec : GateSpec) (c : Claim) (ev : EvidenceRecord)
    (facilities : List Facility) (t : Time) :
    (evaluate spec c ev facilities t).claim = c := rfl

theorem claimTrue_canonical : ClaimTrue canonicalWorld herdClaim :=
  ⟨by simp [EventExists, canonicalWorld, herdClaim], 12,
    by simp [conditionQuantity, canonicalWorld, herdClaim, herd], by decide⟩

theorem factualCorrect_canonical_evaluate :
    FactualCorrect canonicalWorld
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) :=
  ⟨fun _ => by rw [evaluate_claim]; exact claimTrue_canonical,
    fun h => absurd h (by rw [witness_1818.1]; decide)⟩

/-- Evidentiary correctness: the decision names the evidence examined,
and an approval rests on evidence admissible under the gate's rulebook. -/
def EvidentiaryCorrect (spec : GateSpec) (d : GateDecision)
    (ev : EvidenceRecord) (t : Time) : Prop :=
  d.evidenceUsed = [ev.source] ∧
    (d.outcome = GateOutcome.approved → Admissible ev spec.rulebook t)

/-- Procedural correctness: complete trace under the gate specification
(Stage 1818), decided at the stated time. -/
def ProceduralCorrect (spec : GateSpec) (d : GateDecision)
    (t : Time) : Prop :=
  TraceComplete spec d ∧ d.decidedAt = t

/-- Rule-relative correctness: the outcome is the outcome the gate's
evaluation produces on these inputs, under the gate's rule version. -/
def RuleRelativeCorrect (spec : GateSpec) (d : GateDecision)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time) : Prop :=
  d.outcome = (evaluate spec d.claim ev facilities t).outcome ∧
    d.ruleVersion = spec.rulebook.version

/-- Every decision `evaluate` produces is procedurally and rule-relative
correct by construction, composing Stage 1818 trace completeness; and
evidentiary correct, composing Stage 1818 approval requirements. What
`evaluate` cannot guarantee is factual correctness -- that depends on
the world, which the gate does not see. -/
theorem evaluate_correctness_profile (spec : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time) :
    ProceduralCorrect spec (evaluate spec c ev facilities t) t ∧
      RuleRelativeCorrect spec (evaluate spec c ev facilities t)
        ev facilities t ∧
      EvidentiaryCorrect spec (evaluate spec c ev facilities t) ev t := by
  refine ⟨⟨(evaluate_trace_complete spec c ev facilities t).1, rfl⟩,
    ⟨rfl, rfl⟩, (evaluate_trace_complete spec c ev facilities t).2,
    fun h => (evaluate_approved_requires spec c ev facilities t h).1⟩

/-- Headline separation 1 (PARTIAL as a stage, proved in-model):
rule-relative, evidentiary and procedural correctness without factual
correctness. In a world where the herd event never happened, the
canonical admissible evidence still approves the claim: the gate applied
its rule correctly to evidence that does not correspond to reality. -/
theorem correct_but_factually_wrong :
    ∃ w : World,
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
          = GateOutcome.approved ∧
        RuleRelativeCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
          canonicalEvidence [] 10 ∧
        EvidentiaryCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
          canonicalEvidence 10 ∧
        ProceduralCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
          10 ∧
        ¬ FactualCorrect w
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) := by
  refine ⟨⟨[], []⟩, witness_1818.1,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      canonicalEvidence [] 10).2.1,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      canonicalEvidence [] 10).2.2,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      canonicalEvidence [] 10).1, ?_⟩
  intro hfact
  have htrue := hfact.1 witness_1818.1
  exact absurd htrue.1 (by simp [EventExists])

/-- Headline separation 2: factual correctness without procedural
correctness. The canonical approval in the canonical world is factually
correct, but the same decision stripped of its appeal route and
procedure record is procedurally invalid -- right answer, invalid
process. -/
theorem factually_right_procedurally_invalid :
    ∃ d : GateDecision,
      d.outcome = GateOutcome.approved ∧
        FactualCorrect canonicalWorld d ∧
        ¬ ProceduralCorrect recognitionGateSpec d 10 := by
  refine ⟨{ evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10
      with procedure := [], appealRoute := none },
    witness_1818.1, factualCorrect_canonical_evaluate, ?_⟩
  intro hproc
  exact absurd hproc.1.2.2.2.2.1 (by simp)

/-- Separation 3: factual correctness without evidentiary correctness.
A hand-written approval of the true canonical claim resting on
compromised evidence: right about the world, wrong about the evidence. -/
theorem factually_right_evidentiary_wrong :
    ∃ (d : GateDecision) (ev : EvidenceRecord),
      d.outcome = GateOutcome.approved ∧
        FactualCorrect canonicalWorld d ∧
        ¬ EvidentiaryCorrect recognitionGateSpec d ev 10 := by
  refine ⟨evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10,
    { canonicalEvidence with integrity := IntegrityStatus.compromised },
    witness_1818.1,
    factualCorrect_canonical_evaluate, ?_⟩
  intro hev
  have hadm := hev.2 witness_1818.1
  exact absurd hadm.2.1 (by decide)

/-- Witness: all four correctness notions together on the canonical
path in the canonical world -- the valid recognition case Stage 1820
composes. -/
theorem witness_1819 :
    FactualCorrect canonicalWorld
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) ∧
      EvidentiaryCorrect recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
        canonicalEvidence 10 ∧
      ProceduralCorrect recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) 10 ∧
      RuleRelativeCorrect recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
        canonicalEvidence [] 10 := by
  refine ⟨factualCorrect_canonical_evaluate,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      canonicalEvidence [] 10).2.2,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      canonicalEvidence [] 10).1,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      canonicalEvidence [] 10).2.1⟩

/-- NEGATIVE (dropped hypothesis: factual correspondence). Drop the
requirement that admissible evidence correspond to the world, and
rule-relative correctness approves a claim whose event never happened:
correct rule application does not manufacture material truth. This is
the same-model failure bounding any claim that gate correctness alone
establishes factual correctness. -/
theorem factual_leg_drop_NEGATIVE :
    ∃ w : World,
      RuleRelativeCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
          canonicalEvidence [] 10 ∧
        ¬ ClaimTrue w herdClaim := by
  refine ⟨⟨[], []⟩,
    (evaluate_correctness_profile recognitionGateSpec herdClaim
      canonicalEvidence [] 10).2.1, ?_⟩
  intro htrue
  exact absurd htrue.1 (by simp [EventExists])

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.evaluate_correctness_profile
#print axioms InstitutionalAccessControl.correct_but_factually_wrong
#print axioms InstitutionalAccessControl.factually_right_procedurally_invalid
#print axioms InstitutionalAccessControl.factually_right_evidentiary_wrong
#print axioms InstitutionalAccessControl.witness_1819
#print axioms InstitutionalAccessControl.factual_leg_drop_NEGATIVE
