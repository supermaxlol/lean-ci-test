/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GateNetwork1829

/-!
# Sequential gate composition: access is a conjunction (Stage 1830)

Plan objective (Phase C): prove access through sequentially required
gates. For a sequence of required gates access is a conjunction
`A_sequence = A1 ∧ A2 ∧ A3`: every required gate must approve, and a
single sequential failure -- denied, conditional, pending or referred,
four distinct non-approvals -- blocks access completely, even when a
route through the network exists. Approval means the Phase A
`GateOutcome.approved`; conditional/pending/referred are not denial
(Stage 1818) but they are also not passage, which is exactly the
sequential semantics.

Composition (exact): Stage 1829 `canonicalNetwork` /
`canonicalOutcome` / `canonical_reach_entry_market`; Stage 1818
`evaluate_approved_requires` (an approved recognition gate in the
sequence implies admissible evidence and sufficient quantity, so
sequential approval is earned at each gate, not supplied) and
`witness_1818`. Salvage: `Reach` transitivity substrate from the
superseded batch is Stage 1829 `netReach_trans`; the superseded
1830 reachability file alone did not state sequential composition
(remap REBUILD) and is not kept. Overlap: no earlier stage states
conjunction-of-gate-outcomes access; `GateComposition1822` in the
superseded index-based batch stated series/parallel operators without
the governing plan or Phase A outcomes and is superseded by Stages
1830-1831 here (bridge: same ∧/∨ distinction, now over `GateOutcome`).

**Status: PARTIAL.** Sequential composition is proved in-model for a
supplied required-gate list and outcome assignment; which gates are
required, and the legitimacy of their rules, are supplied, not
derived. Phase B evaluation semantics compose by supplying the
assignment. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Sequential access through a list of required gate nodes under an
outcome assignment: every required gate approves. This is the
conjunction semantics; there is no partial passage. -/
def SequentialAccess {Node : Type*} (outcome : Node → GateOutcome)
    (required : List Node) : Prop :=
  ∀ n ∈ required, outcome n = GateOutcome.approved

/-- Headline leg 1: three sequentially required gates give access
exactly when all three approve -- `A1 ∧ A2 ∧ A3`, stated as an
equivalence, not assumed as a definition of the conclusion. -/
theorem sequential_three_iff {Node : Type*}
    (outcome : Node → GateOutcome) (a b c : Node) :
    SequentialAccess outcome [a, b, c] ↔
      outcome a = GateOutcome.approved ∧
        outcome b = GateOutcome.approved ∧
        outcome c = GateOutcome.approved := by
  constructor
  · intro h
    exact ⟨h a (by simp), h b (by simp), h c (by simp)⟩
  · rintro ⟨ha, hb, hc⟩ n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc

/-- Headline leg 2: one sequential failure blocks access completely.
Any required gate whose outcome is not approved -- denied,
conditional, pending or referred -- defeats the whole sequence. -/
theorem sequential_failure_blocks {Node : Type*}
    {outcome : Node → GateOutcome} {required : List Node} {n : Node}
    (hn : n ∈ required) (hfail : outcome n ≠ GateOutcome.approved) :
    ¬ SequentialAccess outcome required :=
  fun h => hfail (h n hn)

/-- Sequential access is monotone in the required list: passing a
longer sequence passes every sub-sequence. Adding a required gate
can only restrict access, never create it. -/
theorem sequentialAccess_mono {Node : Type*}
    {outcome : Node → GateOutcome} {required required' : List Node}
    (hsub : ∀ n ∈ required', n ∈ required)
    (h : SequentialAccess outcome required) :
    SequentialAccess outcome required' :=
  fun n hn => h n (hsub n hn)

/-- Headline (PARTIAL as a stage, proved in-model): on the canonical
path the sequential spine registration → recognition → financing
registration gives access exactly when all three approve; with the
bank's facility granted all three do approve, and the approved
recognition gate in the sequence carries Stage 1818's earned-approval
consequences (admissible evidence, sufficient quantity). -/
theorem sequentialGateComposition1830_PARTIAL :
    SequentialAccess (canonicalOutcome [canonicalFacility]) [1, 5, 7] ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      herdClaim.quantity ≤ canonicalEvidence.statedQuantity := by
  have hseq : SequentialAccess (canonicalOutcome [canonicalFacility])
      [1, 5, 7] := by
    rw [sequential_three_iff]
    refine ⟨?_, ?_, ?_⟩ <;> decide
  have happ : (evaluate recognitionGateSpec herdClaim canonicalEvidence
      [canonicalFacility] 10).outcome = GateOutcome.approved := by decide
  have hreq := evaluate_approved_requires recognitionGateSpec herdClaim
    canonicalEvidence [canonicalFacility] 10 happ
  exact ⟨hseq, hreq.1, hreq.2⟩

/-- Witness (Test A): headline applied -- sequential access on the
canonical spine with the facility granted, composing Stage 1818
`witness_1818`'s approved recognition outcome. -/
theorem witness_1830 :
    SequentialAccess (canonicalOutcome [canonicalFacility]) [1, 5, 7] ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved :=
  ⟨sequentialGateComposition1830_PARTIAL.1, witness_1818.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the facility). Without the
bank's facility the financing gate is conditional, so the same
sequential spine blocks access although registration and recognition
approve and a route entry → market access exists in the network:
pathway existence is not sequential passage, and conditional is not
passage. Same model, one hypothesis dropped. -/
theorem conditional_blocks_sequential_NEGATIVE :
    NetReach canonicalNetwork 0 8 ∧
      canonicalOutcome [] 1 = GateOutcome.approved ∧
      canonicalOutcome [] 5 = GateOutcome.approved ∧
      canonicalOutcome [] 7 = GateOutcome.conditional ∧
      ¬ SequentialAccess (canonicalOutcome []) [1, 5, 7] := by
  refine ⟨canonical_reach_entry_market,
    canonical_outcome_profile.1, canonical_outcome_profile.2.2.2.2.1,
    canonical_outcome_profile.2.2.2.2.2.2.1, ?_⟩
  apply sequential_failure_blocks (n := 7) (by simp)
  rw [canonical_outcome_profile.2.2.2.2.2.2.1]
  decide

/-- NEGATIVE (supplementary): pending also blocks a sequence without
being a denial. A sequence routed through verifier A alone fails
while A's outcome is pending, and pending is distinct from denied
(Stage 1818 `non_denial_outcomes_distinct`). -/
theorem pending_blocks_not_denial_NEGATIVE :
    canonicalOutcome [] 2 = GateOutcome.pending ∧
      GateOutcome.pending ≠ GateOutcome.denied ∧
      ¬ SequentialAccess (canonicalOutcome []) [2, 5, 7] := by
  refine ⟨canonical_outcome_profile.2.1,
    non_denial_outcomes_distinct.2.1, ?_⟩
  apply sequential_failure_blocks (n := 2) (by simp)
  rw [canonical_outcome_profile.2.1]
  decide

/-- Hollow audit (Test D): sequential access is not determined by the
required list or the network. The identical list [1, 5, 7] passes
under the facility assignment and fails under the no-facility
assignment, so the conclusion tracks computed gate outcomes, not a
supplied field. -/
theorem sequential_not_list_field_hollow :
    SequentialAccess (canonicalOutcome [canonicalFacility]) [1, 5, 7] ∧
      ¬ SequentialAccess (canonicalOutcome []) [1, 5, 7] :=
  ⟨witness_1830.1, conditional_blocks_sequential_NEGATIVE.2.2.2.2⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.sequential_three_iff
#print axioms InstitutionalAccessControl.sequential_failure_blocks
#print axioms InstitutionalAccessControl.sequentialAccess_mono
#print axioms InstitutionalAccessControl.sequentialGateComposition1830_PARTIAL
#print axioms InstitutionalAccessControl.witness_1830
#print axioms InstitutionalAccessControl.conditional_blocks_sequential_NEGATIVE
#print axioms InstitutionalAccessControl.pending_blocks_not_denial_NEGATIVE
#print axioms InstitutionalAccessControl.sequential_not_list_field_hollow
