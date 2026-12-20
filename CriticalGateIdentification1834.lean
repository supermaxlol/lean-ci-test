/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import PathEligibility1833

/-!
# Critical gate identification: bottleneck cut vertices (Stage 1834)

Plan objective (Phase C): identify bottleneck gates whose failure
disconnects access paths. A critical gate is a gate node that
separates entry from destination -- a cut vertex: reachable with it,
unreachable without it, so every route passes through it and its
failure to approve blocks every eligible route. The plan's example
is the canonical network exactly: three alternative ownership
verifiers, but one financing registration. The verification layer
has alternatives; the authorization layer does not; financing
registration is the critical gate, and no verifier is.

Identification criterion, proved as an equivalence: `v` separates
`s` from `t` exactly when `t` is reachable from `s` and every
eligible route (under any outcome assignment) requires `v` to
approve. Criticality is therefore identified from route structure
and eligibility behaviour, not read off a supplied label.

Composition (exact): Stage 1829 `Separates` / `bypass_not_separates`
/ `canonical_institutions_distinct` lineage; Stage 1833
`approvedReach_avoids_unapproved` / `canonical_no_route_avoiding_seven`
/ `PathEligible`. Salvage: substance of superseded
`GatekeeperNode1832` (chain separates, bypass destroys separation)
renamed-in to this plan stage per remap and rebuilt on typed edges
with the plan's mixed alternative-plus-bottleneck witness; its
lifecycle-margin legs are gatekeeper-conversion material and are
dropped here. Overlap: `GatekeeperConversion` (Stage 1487) scalar
margins and `CaptureConcentration` Herfindahl shares measure
different objects and are not imported; centrality is not
criticality (Stage 1851).

**Status: PARTIAL.** Cut-vertex criticality is proved in-model for
the supplied topology. Separation is a route fact: it identifies
where institutional power can concentrate, but establishes neither
realised control, rents, nor illegitimacy (Stages 1851, 1866-1867).
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- A critical gate for access from `s` to `t`: a gate node (it
carries a `GateSpec`) that separates `s` from `t`. -/
def CriticalGate {Node : Type*} (net : GateNetwork Node)
    (v s t : Node) : Prop :=
  Separates net v s t ∧ net.gateOf v ≠ none

/-- Headline leg 1: failure of a critical gate blocks all eligible
access. If a separating gate does not approve, no eligible route
from `s` to `t` exists under that assignment. -/
theorem critical_failure_blocks_eligibility {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {v s t : Node} (hcrit : CriticalGate net v s t)
    (hfail : outcome v ≠ GateOutcome.approved) :
    ¬ PathEligible net outcome s t :=
  fun h => hcrit.1.2 (approvedReach_avoids_unapproved hfail h)

/-- A route avoiding `v` is an eligible route under any assignment
that approves every node except possibly `v`. -/
theorem approvedReach_of_reach_avoiding {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {v s t : Node} (ht : t ≠ v)
    (happ : ∀ n, n ≠ v → outcome n = GateOutcome.approved)
    (h : NetReach (removeNode net v) s t) :
    ApprovedReach net outcome s t := by
  revert ht
  induction h with
  | refl _ => intro ht; exact ApprovedReach.refl (happ _ ht)
  | @step a b c k he _ ih =>
      intro ht
      exact ApprovedReach.step (happ a he.2.1) he.1 (ih ht)

/-- Identification criterion: `v` separates `s` from `t` exactly when
`t` is reachable from `s` and every eligible route, under every
outcome assignment, requires `v` to approve. Critical gates are
identified by this behaviour, not by a concentration score. -/
theorem separates_iff_eligible_requires {Node : Type*} [DecidableEq Node]
    {net : GateNetwork Node} {v s t : Node}
    (ht : t ≠ v) :
    Separates net v s t ↔
      NetReach net s t ∧
        ∀ outcome : Node → GateOutcome,
          PathEligible net outcome s t →
            outcome v = GateOutcome.approved := by
  constructor
  · rintro ⟨hreach, hsep⟩
    refine ⟨hreach, fun outcome h => ?_⟩
    by_contra hfail
    exact hsep (approvedReach_avoids_unapproved hfail h)
  · rintro ⟨hreach, hreq⟩
    refine ⟨hreach, fun havoid => ?_⟩
    let outcome : Node → GateOutcome :=
      fun n => if n = v then GateOutcome.denied else GateOutcome.approved
    have hElig : PathEligible net outcome s t :=
      approvedReach_of_reach_avoiding ht
        (fun n hn => by
          show (if n = v then GateOutcome.denied
            else GateOutcome.approved) = GateOutcome.approved
          simp [hn]) havoid
    have hv := hreq outcome hElig
    change (if v = v then GateOutcome.denied else GateOutcome.approved) =
      GateOutcome.approved at hv
    simp at hv

/-- Headline (PARTIAL as a stage, proved in-model): financing
registration (node 7) is a critical gate for entry → market access
in the canonical network, operated by the bank, distinct from both
registry and verifier; and its conditional outcome without a
facility therefore blocks every eligible route (composing Stage
1833's pathway/eligibility separation). -/
theorem criticalGateIdentification1834_PARTIAL :
    CriticalGate canonicalNetwork 7 0 8 ∧
      canonicalNetwork.gateOf 7 = some financingGateSpec ∧
      financingGateSpec.institution = bank ∧
      bank ≠ registry ∧ bank ≠ verifierInst ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 := by
  have hcrit : CriticalGate canonicalNetwork 7 0 8 :=
    ⟨⟨canonical_reach_entry_market,
      canonical_no_route_avoiding_seven⟩, by decide⟩
  refine ⟨hcrit, rfl, rfl, ?_, ?_, ?_⟩
  · exact fun h => canonical_institutions_distinct.1 h.symm
  · exact canonical_institutions_distinct.2.2
  · apply critical_failure_blocks_eligibility hcrit
    rw [canonical_outcome_profile.2.2.2.2.2.2.1]
    decide

/-- Witness (Test A): headline applied -- the mixed network of the
plan: alternative verifiers, single critical financing gate. -/
theorem witness_1834 :
    CriticalGate canonicalNetwork 7 0 8 ∧
      AlternativeAccess (canonicalOutcome []) [2, 3, 4] :=
  ⟨criticalGateIdentification1834_PARTIAL.1,
    alternativeGatePaths1831_PARTIAL.2.2.1⟩

/-- No verifier is critical: removing verifier B leaves a route
entry → market access through verifier A. Alternatives at the
verification layer mean no single verifier is a bottleneck, in
contrast to financing registration. -/
theorem verifier_not_critical :
    ¬ CriticalGate canonicalNetwork 3 0 8 := by
  rintro ⟨⟨-, hsep⟩, -⟩
  apply hsep
  exact @NetReach.step Nat (removeNode canonicalNetwork 3) 0 1 8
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

/-- Canonical network variant with a bypass edge insurance → market
access, skipping financing registration. -/
def canonicalNetworkWithBypass : GateNetwork Nat where
  edge := fun a b k => canonicalNetwork.edge a b k ∨
    (a = 6 ∧ b = 8 ∧ k = EdgeKind.sequentialRequirement)
  roleOf := canonicalRoleOf
  gateOf := canonicalGateOf

/-- NEGATIVE (Test B, dropped hypothesis: no bypass). Add one bypass
edge around financing registration and node 7 is no longer critical
for entry → market access: criticality is a property of the route
structure, destroyed by a single alternative around the bottleneck.
Same gates, same outcomes, one edge added. -/
theorem bypass_destroys_criticality_NEGATIVE :
    CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetworkWithBypass 7 0 8 := by
  refine ⟨criticalGateIdentification1834_PARTIAL.1, ?_⟩
  rintro ⟨⟨-, hsep⟩, -⟩
  apply hsep
  exact @NetReach.step Nat (removeNode canonicalNetworkWithBypass 7) 0 1 8
    EdgeKind.sequentialRequirement
    ⟨Or.inl (canonical_edge (by decide)), by decide, by decide⟩
    (@NetReach.step Nat (removeNode canonicalNetworkWithBypass 7) 1 3 8
      EdgeKind.alternativeRoute
      ⟨Or.inl (canonical_edge (by decide)), by decide, by decide⟩
      (@NetReach.step Nat (removeNode canonicalNetworkWithBypass 7) 3 5 8
        EdgeKind.sequentialRequirement
        ⟨Or.inl (canonical_edge (by decide)), by decide, by decide⟩
        (@NetReach.step Nat (removeNode canonicalNetworkWithBypass 7) 5 6 8
          EdgeKind.sequentialRequirement
          ⟨Or.inl (canonical_edge (by decide)), by decide, by decide⟩
          (@NetReach.step Nat (removeNode canonicalNetworkWithBypass 7) 6 8 8
            EdgeKind.sequentialRequirement
            ⟨Or.inr ⟨rfl, rfl, rfl⟩, by decide, by decide⟩
            (NetReach.refl 8)))))

-- Hollow audit (Test D): criticality is not a field of the node.
-- Node 7 is critical for entry → market access and not critical for
-- entry → insurance, which is reachable without it: the same gate,
-- different destination, different verdict.
theorem criticality_not_node_field_hollow :
    CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetwork 7 0 6 := by
  refine ⟨criticalGateIdentification1834_PARTIAL.1, ?_⟩
  rintro ⟨⟨-, hsep⟩, -⟩
  apply hsep
  exact @NetReach.step Nat (removeNode canonicalNetwork 7) 0 1 6
    EdgeKind.sequentialRequirement
    ⟨canonical_edge (by decide), by decide, by decide⟩
    (@NetReach.step Nat (removeNode canonicalNetwork 7) 1 3 6
      EdgeKind.alternativeRoute
      ⟨canonical_edge (by decide), by decide, by decide⟩
      (@NetReach.step Nat (removeNode canonicalNetwork 7) 3 5 6
        EdgeKind.sequentialRequirement
        ⟨canonical_edge (by decide), by decide, by decide⟩
        (@NetReach.step Nat (removeNode canonicalNetwork 7) 5 6 6
          EdgeKind.sequentialRequirement
          ⟨canonical_edge (by decide), by decide, by decide⟩
          (NetReach.refl 6))))

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.critical_failure_blocks_eligibility
#print axioms InstitutionalAccessControl.approvedReach_of_reach_avoiding
#print axioms InstitutionalAccessControl.separates_iff_eligible_requires
#print axioms InstitutionalAccessControl.criticalGateIdentification1834_PARTIAL
#print axioms InstitutionalAccessControl.witness_1834
#print axioms InstitutionalAccessControl.verifier_not_critical
#print axioms InstitutionalAccessControl.bypass_destroys_criticality_NEGATIVE
#print axioms InstitutionalAccessControl.criticality_not_node_field_hollow
