/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SequentialGateComposition1830

/-!
# Alternative gate paths: access is a disjunction (Stage 1831)

Plan objective (Phase C): represent alternative ways of obtaining
authorization. For alternative pathways access is a disjunction
`A_alternative = A1 ∨ A2`: one approving alternative suffices, and
one failure -- pending or denied -- need not terminate the pathway
when an independent alternative approves. This is the exact dual of
Stage 1830 sequential conjunction, and the contrast is proved, not
asserted: the same verifier layer that passes as alternatives fails
as a sequence.

Composition (exact): Stage 1829 `canonicalOutcome` computed profile
(verifier A pending, B approved, C denied on common-path evidence
variants); Stage 1830 `SequentialAccess` /
`sequential_failure_blocks` for the ∧/∨ contrast; Stage 1818
`non_denial_outcomes_distinct`. Salvage: none kept as-is from the
superseded batch (its 1831 quorum file is evidence machinery for
Stages 1814-1815 per remap, dropped here; quorum truth must not be
collapsed into authorization, plan Part II.1). The diamond-route
substance of superseded `RedundantRoutes1834` belongs to Stage 1835
resilience and is rebuilt there.

**Status: PARTIAL.** Alternative composition is proved in-model for a
supplied alternative list and outcome assignment; independence of the
alternatives in any real institution (common ownership, shared data)
is not established here and belongs to Phases E-F. Counts 0/2/10
unchanged.
-/

namespace InstitutionalAccessControl

/-- Alternative access through a list of alternative gate nodes under
an outcome assignment: at least one alternative approves. This is
the disjunction semantics. -/
def AlternativeAccess {Node : Type*} (outcome : Node → GateOutcome)
    (alternatives : List Node) : Prop :=
  ∃ n ∈ alternatives, outcome n = GateOutcome.approved

/-- Headline leg 1: two alternatives give access exactly when at
least one approves -- `A1 ∨ A2` as an equivalence. -/
theorem alternative_two_iff {Node : Type*}
    (outcome : Node → GateOutcome) (a b : Node) :
    AlternativeAccess outcome [a, b] ↔
      outcome a = GateOutcome.approved ∨
        outcome b = GateOutcome.approved := by
  constructor
  · rintro ⟨n, hn, hpass⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact Or.inl hpass
    · exact Or.inr hpass
  · rintro (ha | hb)
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩

/-- Headline leg 2: one failure need not terminate the pathway. If
some alternative approves, alternative access holds regardless of
every other alternative's outcome. -/
theorem alternative_survives_failure {Node : Type*}
    {outcome : Node → GateOutcome} {alternatives : List Node}
    {n : Node} (hn : n ∈ alternatives)
    (hpass : outcome n = GateOutcome.approved) :
    AlternativeAccess outcome alternatives :=
  ⟨n, hn, hpass⟩

/-- Alternative access is monotone in the alternative list: adding
alternatives can only create access, never destroy it -- the dual of
Stage 1830 `sequentialAccess_mono`. -/
theorem alternativeAccess_mono {Node : Type*}
    {outcome : Node → GateOutcome}
    {alternatives alternatives' : List Node}
    (hsub : ∀ n ∈ alternatives, n ∈ alternatives')
    (h : AlternativeAccess outcome alternatives) :
    AlternativeAccess outcome alternatives' := by
  obtain ⟨n, hn, hpass⟩ := h
  exact ⟨n, hsub n hn, hpass⟩

/-- No approving alternative, no access: disjunction is not magic.
If every alternative fails to approve, alternative access fails. -/
theorem alternative_all_fail {Node : Type*}
    {outcome : Node → GateOutcome} {alternatives : List Node}
    (h : ∀ n ∈ alternatives, outcome n ≠ GateOutcome.approved) :
    ¬ AlternativeAccess outcome alternatives := by
  rintro ⟨n, hn, hpass⟩
  exact h n hn hpass

/-- Headline (PARTIAL as a stage, proved in-model): at the canonical
verifier layer, A pends and C denies, yet alternative access holds
through B -- while the identical layer read as a sequence fails
(Stage 1830). Sequential ∧ and alternative ∨ have radically
different failure properties on the same gates and outcomes. -/
theorem alternativeGatePaths1831_PARTIAL :
    canonicalOutcome [] 2 = GateOutcome.pending ∧
      canonicalOutcome [] 4 = GateOutcome.denied ∧
      AlternativeAccess (canonicalOutcome []) [2, 3, 4] ∧
      ¬ SequentialAccess (canonicalOutcome []) [2, 3, 4] := by
  refine ⟨canonical_outcome_profile.2.1,
    canonical_outcome_profile.2.2.2.1,
    alternative_survives_failure (n := 3) (by simp)
      canonical_outcome_profile.2.2.1, ?_⟩
  apply sequential_failure_blocks (n := 2) (by simp)
  rw [canonical_outcome_profile.2.1]
  decide

/-- Witness (Test A): headline applied -- alternative access through
verifier B on the common path. -/
theorem witness_1831 :
    AlternativeAccess (canonicalOutcome []) [2, 3, 4] ∧
      canonicalOutcome [] 3 = GateOutcome.approved :=
  ⟨alternativeGatePaths1831_PARTIAL.2.2.1,
    canonical_outcome_profile.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the approving alternative).
Remove verifier B from the alternative list and the remaining
pending/denied alternatives give no access, although the route
through them still exists in the network. Alternatives preserve
access only when at least one actually approves. -/
theorem approving_alternative_drop_NEGATIVE :
    NetReach canonicalNetwork 1 5 ∧
      ¬ AlternativeAccess (canonicalOutcome []) [2, 4] := by
  refine ⟨?_, alternative_all_fail ?_⟩
  · exact @NetReach.step Nat canonicalNetwork 1 2 5
      EdgeKind.alternativeRoute (canonical_edge (by decide))
      (@NetReach.step Nat canonicalNetwork 2 5 5
        EdgeKind.sequentialRequirement (canonical_edge (by decide))
        (NetReach.refl 5))
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [canonical_outcome_profile.2.1]; decide
    · rw [canonical_outcome_profile.2.2.2.1]; decide

/-- Hollow audit (Test D): alternative access tracks computed
outcomes, not the list. The same alternatives [2, 4] fail under the
canonical assignment and pass under the verified-A assignment, where
A's evidence has actually been verified. -/
theorem alternative_not_list_field_hollow :
    ¬ AlternativeAccess (canonicalOutcome []) [2, 4] ∧
      AlternativeAccess (canonicalOutcomeVerifiedA []) [2, 4] :=
  ⟨approving_alternative_drop_NEGATIVE.2,
    alternative_survives_failure (n := 2) (by simp)
      canonical_outcome_profile.2.2.2.2.2.2.2.2⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.alternative_two_iff
#print axioms InstitutionalAccessControl.alternative_survives_failure
#print axioms InstitutionalAccessControl.alternativeAccess_mono
#print axioms InstitutionalAccessControl.alternative_all_fail
#print axioms InstitutionalAccessControl.alternativeGatePaths1831_PARTIAL
#print axioms InstitutionalAccessControl.witness_1831
#print axioms InstitutionalAccessControl.approving_alternative_drop_NEGATIVE
#print axioms InstitutionalAccessControl.alternative_not_list_field_hollow
