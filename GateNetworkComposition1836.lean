/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AlternativePathResilience1835

/-!
# Gate network composition: complete pathway network (Stage 1836)

Plan objective (Phase C capstone, second major milestone): prove
compositional results over a complete institutional pathway network
-- one genuine network with sequential, alternative, conditional and
bottleneck pathways on one system, one actor set, one rulebook
family, one evidence family (plan Part VI.3). The headline assembles
Stages 1829-1835 by applying their theorems on the canonical
network, not by restating their proofs: typed network and route;
sequential conjunction on the spine; alternative disjunction at the
verifier layer; conditional branch at financing; pathway existence
without eligibility when the facility is absent; financing
registration identified as the critical gate while verifier B is not;
participation resilient to verifier removal when an approving
alternative exists and not when none does, checked at the two
canonical instances (a general iff is not proved); and, with the facility granted, an
eligible route entry → market access whose financing gate decision
carries a complete Stage 1818 trace, recognition still not financing.

Composition (exact): Stage 1829 `gateNetwork1829_PARTIAL`; Stage 1830
`sequentialGateComposition1830_PARTIAL`; Stage 1831
`alternativeGatePaths1831_PARTIAL`; Stage 1832
`conditionalGatePaths1832_PARTIAL`; Stage 1833
`pathEligibility1833_PARTIAL` / `pathway_not_eligibility_NEGATIVE`;
Stage 1834 `criticalGateIdentification1834_PARTIAL` /
`verifier_not_critical`; Stage 1835
`alternativePathResilience1835_PARTIAL` /
`pathway_resilience_not_participation_NEGATIVE`; Stage 1818
`evaluate_trace_complete`; Stage 1817 `recognition_not_financing`.
Salvage: none at this number from the superseded batch (its capture
boundary file is Stages 1851/1866 concentration material per remap,
dropped here); network composition was MISSING there.

**Status: PARTIAL.** The composition is proved in-model on the
canonical network. It does not establish appeal effectiveness
(Phase D), authority separation (Phase E), feedback dynamics
(Phase F), institutional viability (Phase G), or any material,
epistemic or normative validity of the supplied topology and rules.
Phase B gate semantics (Stages 1821-1828) compose by supplying the
outcome assignment; here outcomes are computed by Stage 1818
`evaluate`. Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- Headline (PARTIAL as a stage, proved in-model): the complete
canonical pathway network, all Phase C legs on one system.

1. Typed network: entry reaches market access; one alternative
   edge and one sequential edge are exhibited. No appeal-edge
   leg is in this headline.
2. Sequential ∧: registration, recognition and financing
   registration all approve with the facility granted.
3. Alternative ∨: verifier A pending and C denied do not terminate
   the verifier layer, which passes through B; read as a sequence
   the same layer fails.
4. Conditional branch: without a facility financing is conditional;
   the branch requirement is met once the facility is granted.
   Unmet-without-facility and approval-on-re-evaluation are
   Stage 1832 legs, not conjuncts here.
5. Pathway ≠ eligibility: without the facility the pathway exists
   and the actor is not eligible; with it, an eligible route exists.
6. Bottleneck: financing registration is critical for
   entry → market access; verifier B is not. Verifiers A and C
   are not checked here.
7. Resilience at two instances: with verifier A verified and the
   facility granted, removing verifier B preserves participation;
   under the canonical assignment it does not. No general iff
   over assignments is proved.
8. Traces and separation: the financing decision carries a complete
   trace, and recognition is not financing authorization. -/
theorem gateNetworkComposition1836_PARTIAL :
    NetReach canonicalNetwork 0 8 ∧
      canonicalNetwork.edge 1 3 EdgeKind.alternativeRoute ∧
      canonicalNetwork.edge 7 8 EdgeKind.sequentialRequirement ∧
      SequentialAccess (canonicalOutcome [canonicalFacility])
        [1, 5, 7] ∧
      AlternativeAccess (canonicalOutcome []) [2, 3, 4] ∧
      ¬ SequentialAccess (canonicalOutcome []) [2, 3, 4] ∧
      canonicalOutcome [] 7 = GateOutcome.conditional ∧
      BranchRequirementMet GateOutcome.conditional
        (FinancingAuthorized [canonicalFacility] herdClaim) True ∧
      PathwayExists canonicalNetwork 0 8 ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 ∧
      PathEligible canonicalNetwork
        (canonicalOutcome [canonicalFacility]) 0 8 ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetwork 3 0 8 ∧
      ResilientParticipation canonicalNetwork
        (canonicalOutcomeVerifiedA [canonicalFacility]) 3 0 8 ∧
      ¬ ResilientParticipation canonicalNetwork
        (canonicalOutcome [canonicalFacility]) 3 0 8 ∧
      TraceComplete financingGateSpec
        (evaluate financingGateSpec herdClaim canonicalEvidence [] 10) ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨gateNetwork1829_PARTIAL.1,
    gateNetwork1829_PARTIAL.2.1,
    gateNetwork1829_PARTIAL.2.2.1,
    sequentialGateComposition1830_PARTIAL.1,
    alternativeGatePaths1831_PARTIAL.2.2.1,
    alternativeGatePaths1831_PARTIAL.2.2.2,
    conditionalGatePaths1832_PARTIAL.1,
    conditionalGatePaths1832_PARTIAL.2.2.2.2.2.1,
    pathway_not_eligibility_NEGATIVE.1,
    pathway_not_eligibility_NEGATIVE.2,
    pathEligibility1833_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.1,
    verifier_not_critical,
    alternativePathResilience1835_PARTIAL.1,
    pathway_resilience_not_participation_NEGATIVE.2.2,
    gateNetwork1829_PARTIAL.2.2.2.2.2.2.2.2.2,
    recognition_not_financing.1,
    recognition_not_financing.2⟩

/-- Witness: three legs re-projected from the closed headline.
The headline has no hypotheses, so this is not a
hypothesis-inhabiting witness. -/
theorem witness_1836 :
    PathEligible canonicalNetwork (canonicalOutcome [canonicalFacility])
        0 8 ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      AlternativeAccess (canonicalOutcome []) [2, 3, 4] :=
  ⟨gateNetworkComposition1836_PARTIAL.2.2.2.2.2.2.2.2.2.2.1,
    gateNetworkComposition1836_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.1,
    gateNetworkComposition1836_PARTIAL.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the facility). Remove the
bank's facility and the complete network -- typed routes,
alternatives, conditional branch, critical gate all intact -- gives
no eligible access: sequential composition blocks at the conditional
financing gate. Network completeness does not substitute for a
required gate approving. Same system, one hypothesis dropped. -/
theorem facility_drop_blocks_network_NEGATIVE :
    NetReach canonicalNetwork 0 8 ∧
      AlternativeAccess (canonicalOutcome []) [2, 3, 4] ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ SequentialAccess (canonicalOutcome []) [1, 5, 7] ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 :=
  ⟨canonical_reach_entry_market,
    alternativeGatePaths1831_PARTIAL.2.2.1,
    criticalGateIdentification1834_PARTIAL.1,
    conditional_blocks_sequential_NEGATIVE.2.2.2.2,
    pathway_not_eligibility_NEGATIVE.2⟩

/-- Hollow audit (Test D): the composition conclusion is not a field
of the network. Identical topology, gates, rules and evidence family
give eligible access under the facility assignment and no eligible
access under the no-facility assignment; every leg of the headline
tracks computed gate outcomes and route structure together. -/
theorem composition_not_topology_field_hollow :
    PathEligible canonicalNetwork (canonicalOutcome [canonicalFacility])
        0 8 ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 ∧
      NetReach canonicalNetwork 0 8 :=
  ⟨witness_1836.1, facility_drop_blocks_network_NEGATIVE.2.2.2.2,
    canonical_reach_entry_market⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.gateNetworkComposition1836_PARTIAL
#print axioms InstitutionalAccessControl.witness_1836
#print axioms InstitutionalAccessControl.facility_drop_blocks_network_NEGATIVE
#print axioms InstitutionalAccessControl.composition_not_topology_field_hollow
