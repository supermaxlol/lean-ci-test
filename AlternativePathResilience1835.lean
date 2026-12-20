/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CriticalGateIdentification1834

/-!
# Alternative path resilience: alternatives preserve participation
(Stage 1835)

Plan objective (Phase C): establish conditions under which
alternative routes preserve participation. Participation is actual
eligibility (Stage 1833), not mere pathway existence: resilience
under removal of a gate means an eligible route survives in the
network without that gate. The condition is exact -- an alternative
route whose gates actually approve. A surviving route through
pending or denied alternatives is pathway resilience only, and the
NEGATIVE below shows it does not preserve participation.

Composition (exact): Stage 1831 `alternative_survives_failure`;
Stage 1833 `PathEligible` / `approvedReach_preserves`; Stage 1834
`verifier_not_critical` contrast (no verifier separates, yet
participation can still be lost when the only approving verifier is
removed -- non-criticality of the node is weaker than resilience of
eligibility). Salvage: substance of superseded
`RedundantRoutes1834` (diamond survives removal of either
intermediate) renamed-in to this plan stage per remap and rebuilt
as eligibility preservation, not only reachability; its scalar
error-factor leg is dropped.

**Status: PARTIAL.** Single-gate-removal resilience is proved
in-model. Correlated failure, common ownership of alternatives and
dynamic feedback are not established (Phases E-F); alternatives that
share a controller are not independent merely because routes differ.
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Participation is preserved under removal of gate `v`: an eligible
route from `s` to `t` survives in the network without `v`. -/
def ResilientParticipation {Node : Type*} (net : GateNetwork Node)
    (outcome : Node → GateOutcome) (v s t : Node) : Prop :=
  PathEligible (removeNode net v) outcome s t

/-- Headline leg 1: an eligible alternative route avoiding `v` is
exactly the condition preserving participation under removal of `v`,
and it also gives eligibility in the original network. -/
theorem resilient_of_eligible_alternative {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {v s t : Node}
    (h : PathEligible (removeNode net v) outcome s t) :
    ResilientParticipation net outcome v s t ∧
      PathwayExists net s t :=
  ⟨h, netReach_removeNode_imp (pathEligible_imp_pathway h)⟩

/-- Headline (PARTIAL as a stage, proved in-model): when verifier
A's evidence has been verified and the facility is granted, removing
verifier B preserves participation entry → market access through
verifier A -- every gate on the surviving route approves. Removing
the pending verifier A under the canonical assignment likewise
preserves participation through B. -/
theorem alternativePathResilience1835_PARTIAL :
    ResilientParticipation canonicalNetwork
        (canonicalOutcomeVerifiedA [canonicalFacility]) 3 0 8 ∧
      ResilientParticipation canonicalNetwork
        (canonicalOutcome [canonicalFacility]) 2 0 8 := by
  constructor
  · exact @ApprovedReach.step Nat (removeNode canonicalNetwork 3) (canonicalOutcomeVerifiedA [canonicalFacility]) 0 1 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
      (@ApprovedReach.step Nat (removeNode canonicalNetwork 3) (canonicalOutcomeVerifiedA [canonicalFacility]) 1 2 8 EdgeKind.alternativeRoute (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
        (@ApprovedReach.step Nat (removeNode canonicalNetwork 3) (canonicalOutcomeVerifiedA [canonicalFacility]) 2 5 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
          (@ApprovedReach.step Nat (removeNode canonicalNetwork 3) (canonicalOutcomeVerifiedA [canonicalFacility]) 5 6 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
            (@ApprovedReach.step Nat (removeNode canonicalNetwork 3) (canonicalOutcomeVerifiedA [canonicalFacility]) 6 7 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
              (@ApprovedReach.step Nat (removeNode canonicalNetwork 3) (canonicalOutcomeVerifiedA [canonicalFacility]) 7 8 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
                (ApprovedReach.refl (by decide)))))))
  · exact @ApprovedReach.step Nat (removeNode canonicalNetwork 2) (canonicalOutcome [canonicalFacility]) 0 1 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
      (@ApprovedReach.step Nat (removeNode canonicalNetwork 2) (canonicalOutcome [canonicalFacility]) 1 3 8 EdgeKind.alternativeRoute (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
        (@ApprovedReach.step Nat (removeNode canonicalNetwork 2) (canonicalOutcome [canonicalFacility]) 3 5 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
          (@ApprovedReach.step Nat (removeNode canonicalNetwork 2) (canonicalOutcome [canonicalFacility]) 5 6 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
            (@ApprovedReach.step Nat (removeNode canonicalNetwork 2) (canonicalOutcome [canonicalFacility]) 6 7 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
              (@ApprovedReach.step Nat (removeNode canonicalNetwork 2) (canonicalOutcome [canonicalFacility]) 7 8 8 EdgeKind.sequentialRequirement (by decide) ⟨canonical_edge (by decide), by decide, by decide⟩
                (ApprovedReach.refl (by decide)))))))

/-- Witness (Test A): headline applied -- participation survives
removal of verifier B through the verified alternative A, composing
Stage 1831 alternative access at the verifier layer. -/
theorem witness_1835 :
    ResilientParticipation canonicalNetwork
        (canonicalOutcomeVerifiedA [canonicalFacility]) 3 0 8 ∧
      AlternativeAccess (canonicalOutcomeVerifiedA []) [2, 4] :=
  ⟨alternativePathResilience1835_PARTIAL.1,
    alternative_not_list_field_hollow.2⟩

/-- NEGATIVE (Test B, dropped hypothesis: an approving alternative).
Under the canonical assignment only verifier B approves. Remove B
and a pathway entry → market access still exists through A or C --
B is not a critical gate (Stage 1834) -- but participation is not
preserved: no eligible route survives, because every surviving
verifier outcome is pending or denied. Route redundancy without an
approving alternative is not resilience. Same network, one
hypothesis (A verified) dropped. -/
theorem pathway_resilience_not_participation_NEGATIVE :
    ¬ CriticalGate canonicalNetwork 3 0 8 ∧
      PathwayExists (removeNode canonicalNetwork 3) 0 8 ∧
      ¬ ResilientParticipation canonicalNetwork
        (canonicalOutcome [canonicalFacility]) 3 0 8 := by
  refine ⟨verifier_not_critical, ?_, ?_⟩
  · exact @NetReach.step Nat (removeNode canonicalNetwork 3) 0 1 8
      EdgeKind.sequentialRequirement
      ⟨canonical_edge (by decide), by decide, by decide⟩
      (@NetReach.step Nat (removeNode canonicalNetwork 3) 1 2 8
        EdgeKind.alternativeRoute
        ⟨canonical_edge (by decide), by decide, by decide⟩
        (@NetReach.step Nat (removeNode canonicalNetwork 3) 2 5 8
          EdgeKind.sequentialRequirement
          ⟨canonical_edge (by decide), by decide, by decide⟩
          (@NetReach.step Nat (removeNode canonicalNetwork 3) 5 6 8
            EdgeKind.sequentialRequirement
            ⟨canonical_edge (by decide), by decide, by decide⟩
            (@NetReach.step Nat (removeNode canonicalNetwork 3) 6 7 8
              EdgeKind.sequentialRequirement
              ⟨canonical_edge (by decide), by decide, by decide⟩
              (@NetReach.step Nat (removeNode canonicalNetwork 3) 7 8 8
                EdgeKind.sequentialRequirement
                ⟨canonical_edge (by decide), by decide, by decide⟩
                (NetReach.refl 8))))))
  · intro h
    have hpres := approvedReach_preserves
      (P := fun n => n ≤ 1) ?_ h (by decide)
    · omega
    · intro x y k hx _ hyapp he
      obtain ⟨hmem, -, hy3⟩ := he
      change (x, y, k) ∈ canonicalEdges at hmem
      simp only [canonicalEdges, List.mem_cons,
        Prod.mk.injEq] at hmem
      have hy2 : canonicalOutcome [canonicalFacility] 2 ≠
          GateOutcome.approved := by decide
      have hy4 : canonicalOutcome [canonicalFacility] 4 ≠
          GateOutcome.approved := by decide
      rcases hmem with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
        ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
        ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
        ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp_all

/-- Hollow audit (Test D): resilience is not a field of the network
topology. The identical removal of verifier B preserves
participation under the verified-A assignment and destroys it under
the canonical assignment. -/
theorem resilience_not_topology_field_hollow :
    ResilientParticipation canonicalNetwork
        (canonicalOutcomeVerifiedA [canonicalFacility]) 3 0 8 ∧
      ¬ ResilientParticipation canonicalNetwork
        (canonicalOutcome [canonicalFacility]) 3 0 8 :=
  ⟨witness_1835.1,
    pathway_resilience_not_participation_NEGATIVE.2.2⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.resilient_of_eligible_alternative
#print axioms InstitutionalAccessControl.alternativePathResilience1835_PARTIAL
#print axioms InstitutionalAccessControl.witness_1835
#print axioms InstitutionalAccessControl.pathway_resilience_not_participation_NEGATIVE
#print axioms InstitutionalAccessControl.resilience_not_topology_field_hollow
