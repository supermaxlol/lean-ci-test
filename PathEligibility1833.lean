/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConditionalGatePaths1832

/-!
# Path eligibility: pathway existence is not eligibility (Stage 1833)

Plan objective (Phase C): distinguish existence of a pathway from
actual eligibility. A route can exist in the network while the actor
is not eligible to traverse it -- some gate on every route has not
approved -- and approving outcomes without a route grant nothing.
Eligibility is therefore a route through approving gates
(`ApprovedReach`), strictly stronger than reachability
(`PathwayExists`), and the strictness is proved on the canonical
path in both directions.

Composition (exact): Stage 1829 `NetReach` / `removeNode` /
`canonical_reach_entry_market` / computed `canonicalOutcome` profile;
Stage 1832 conditional financing outcome (the gate that makes the
existing pathway ineligible without a facility). Salvage: none at
this number from the superseded batch (its centrality file is
concentration measurement, Stages 1851/1866 per remap, dropped
here); eligibility was MISSING there. Overlap: earlier eligibility
predicates in the base are scalar/threshold conditions inside single
gates; none states route-through-approving-gates over a typed
network, so nothing is duplicated.

**Status: PARTIAL.** The pathway/eligibility distinction is proved
in-model. Eligibility here is institutional-formal only: an eligible
path establishes neither material condition, evidence truth, nor
rule legitimacy, and outcome assignments are computed by Stage 1818
`evaluate` on supplied evidence. Counts 0/2/10 unchanged. No
publish, merge or push.
-/

namespace InstitutionalAccessControl

/-- A pathway exists from `s` to `t` when `t` is reachable from `s`
along typed routes, whatever the gate outcomes are. -/
def PathwayExists {Node : Type*} (net : GateNetwork Node)
    (s t : Node) : Prop :=
  NetReach net s t

/-- An eligible route: reachability in which every node traversed,
including both endpoints, has outcome approved. Entry and
destination nodes carry the no-gate approved convention of Stage
1829; every gate node on the route must actually have approved. -/
inductive ApprovedReach {Node : Type*} (net : GateNetwork Node)
    (outcome : Node → GateOutcome) : Node → Node → Prop where
  | refl {a : Node} :
      outcome a = GateOutcome.approved → ApprovedReach net outcome a a
  | step {a b c : Node} {k : EdgeKind} :
      outcome a = GateOutcome.approved → net.edge a b k →
      ApprovedReach net outcome b c → ApprovedReach net outcome a c

/-- Actual eligibility: an eligible route from `s` to `t` exists. -/
def PathEligible {Node : Type*} (net : GateNetwork Node)
    (outcome : Node → GateOutcome) (s t : Node) : Prop :=
  ApprovedReach net outcome s t

/-- The target of an eligible route has approved. -/
theorem approvedReach_target_approved {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {s t : Node} (h : ApprovedReach net outcome s t) :
    outcome t = GateOutcome.approved := by
  induction h with
  | refl happ => exact happ
  | step _ _ _ ih => exact ih

/-- The source of an eligible route has approved. -/
theorem approvedReach_source_approved {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {s t : Node} (h : ApprovedReach net outcome s t) :
    outcome s = GateOutcome.approved := by
  cases h with
  | refl happ => exact happ
  | step happ _ _ => exact happ

/-- Headline leg 1: eligibility implies pathway existence. An
eligible route is a route. -/
theorem pathEligible_imp_pathway {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {s t : Node} (h : PathEligible net outcome s t) :
    PathwayExists net s t := by
  induction h with
  | refl _ => exact NetReach.refl _
  | step _ he _ ih => exact NetReach.step he ih

/-- An eligible route avoids every gate that has not approved: if
`outcome v` is not approved, eligibility from `s` to `t` already
holds as plain reachability in the network with `v` removed. This
is the identification lemma Stage 1834 uses: a separating gate that
fails blocks every eligible route. -/
theorem approvedReach_avoids_unapproved {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {v s t : Node} (hv : outcome v ≠ GateOutcome.approved)
    (h : ApprovedReach net outcome s t) :
    NetReach (removeNode net v) s t := by
  induction h with
  | refl _ =>
      exact NetReach.refl _
  | @step a b c k happ he _ ih =>
      have hav : a ≠ v := fun hEq => hv (hEq ▸ happ)
      have hbv : b ≠ v := by
        intro hEq
        apply hv
        rw [← hEq]
        exact approvedReach_source_approved ‹ApprovedReach net outcome b c›
      exact NetReach.step ⟨he, hav, hbv⟩ ih

/-- Invariant preservation along eligible routes, with both endpoint
approvals available: if `P` holds at `s` and every approved-to-
approved typed edge preserves `P`, then `P` holds at `t`. Workhorse
for non-eligibility NEGATIVEs in Stage 1835. -/
theorem approvedReach_preserves {Node : Type*}
    {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {s t : Node} {P : Node → Prop}
    (hP : ∀ x y k, P x → outcome x = GateOutcome.approved →
      outcome y = GateOutcome.approved → net.edge x y k → P y)
    (h : ApprovedReach net outcome s t) (hs : P s) : P t := by
  induction h with
  | refl _ => exact hs
  | step happ he hsub ih =>
      exact ih (hP _ _ _ hs happ
        (approvedReach_source_approved hsub) he)

/-- The only canonical edge into market access is the sequential
financing-registration edge 7 → 8. -/
theorem canonical_edge_target_eight {a : Nat} {k : EdgeKind}
    (h : canonicalNetwork.edge a 8 k) : a = 7 := by
  change (a, 8, k) ∈ canonicalEdges at h
  simp [canonicalEdges] at h
  omega

/-- Removing the financing-registration node disconnects entry from
market access in the canonical network: every route to 8 passes
through 7. (Stage 1834 names this criticality; the route fact is
proved here where eligibility needs it.) -/
theorem canonical_no_route_avoiding_seven :
    ¬ NetReach (removeNode canonicalNetwork 7) 0 8 := by
  intro h
  have hpres := netReach_preserves
    (P := fun n => n ≠ 8) ?_ h (by decide)
  · exact hpres rfl
  · intro x y k _ he
    obtain ⟨hedge, hx7, -⟩ := he
    intro hy
    subst hy
    have hx : x = 7 := canonical_edge_target_eight hedge
    exact hx7 hx

/-- Headline (PARTIAL as a stage, proved in-model): with the facility
granted the canonical path is actually eligible entry → market
access, through verifier B, every gate on the route approving. -/
theorem pathEligibility1833_PARTIAL :
    PathEligible canonicalNetwork (canonicalOutcome [canonicalFacility])
      0 8 ∧
      PathwayExists canonicalNetwork 0 8 := by
  refine ⟨?_, canonical_reach_entry_market⟩
  exact @ApprovedReach.step Nat canonicalNetwork (canonicalOutcome [canonicalFacility]) 0 1 8 EdgeKind.sequentialRequirement (by decide) (canonical_edge (by decide))
    (@ApprovedReach.step Nat canonicalNetwork (canonicalOutcome [canonicalFacility]) 1 3 8 EdgeKind.alternativeRoute (by decide) (canonical_edge (by decide))
      (@ApprovedReach.step Nat canonicalNetwork (canonicalOutcome [canonicalFacility]) 3 5 8 EdgeKind.sequentialRequirement (by decide) (canonical_edge (by decide))
        (@ApprovedReach.step Nat canonicalNetwork (canonicalOutcome [canonicalFacility]) 5 6 8 EdgeKind.sequentialRequirement (by decide) (canonical_edge (by decide))
          (@ApprovedReach.step Nat canonicalNetwork (canonicalOutcome [canonicalFacility]) 6 7 8 EdgeKind.sequentialRequirement (by decide) (canonical_edge (by decide))
            (@ApprovedReach.step Nat canonicalNetwork (canonicalOutcome [canonicalFacility]) 7 8 8 EdgeKind.sequentialRequirement (by decide) (canonical_edge (by decide))
              (ApprovedReach.refl (by decide)))))))

/-- Witness (Test A): headline applied, eligibility and pathway
together on the common path. -/
theorem witness_1833 :
    PathEligible canonicalNetwork (canonicalOutcome [canonicalFacility])
        0 8 ∧
      canonicalOutcome [canonicalFacility] 7 = GateOutcome.approved :=
  ⟨pathEligibility1833_PARTIAL.1,
    canonical_outcome_profile.2.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the facility). Without the
facility the pathway entry → market access still exists, but the
actor is not eligible to traverse it: the financing gate is
conditional, every route passes through it, and an eligible route
would avoid it -- contradiction. Pathway existence does not imply
actual eligibility. Same network, one hypothesis dropped. -/
theorem pathway_not_eligibility_NEGATIVE :
    PathwayExists canonicalNetwork 0 8 ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 := by
  refine ⟨canonical_reach_entry_market, ?_⟩
  intro h
  have hv : canonicalOutcome [] 7 ≠ GateOutcome.approved := by
    rw [canonical_outcome_profile.2.2.2.2.2.2.1]; decide
  exact canonical_no_route_avoiding_seven
    (approvedReach_avoids_unapproved hv h)

/-- NEGATIVE (supplementary, converse direction): approving outcomes
without a pathway grant nothing. With the facility granted every
spine gate approves, but in the network with the financing node
removed there is no eligible route entry → market access, because
eligibility would give a pathway. -/
theorem eligibility_without_pathway_NEGATIVE :
    SequentialAccess (canonicalOutcome [canonicalFacility]) [1, 5, 7] ∧
      ¬ PathEligible (removeNode canonicalNetwork 7)
        (canonicalOutcome [canonicalFacility]) 0 8 :=
  ⟨witness_1830.1, fun h =>
    canonical_no_route_avoiding_seven (pathEligible_imp_pathway h)⟩

/-- Hollow audit (Test D): eligibility is not a field of the network
or the pathway. The identical network and pathway are eligible under
the facility assignment and ineligible under the no-facility
assignment. -/
theorem eligibility_not_pathway_field_hollow :
    PathwayExists canonicalNetwork 0 8 ∧
      PathEligible canonicalNetwork (canonicalOutcome [canonicalFacility])
        0 8 ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 :=
  ⟨canonical_reach_entry_market, witness_1833.1,
    pathway_not_eligibility_NEGATIVE.2⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.approvedReach_target_approved
#print axioms InstitutionalAccessControl.pathEligible_imp_pathway
#print axioms InstitutionalAccessControl.approvedReach_avoids_unapproved
#print axioms InstitutionalAccessControl.approvedReach_preserves
#print axioms InstitutionalAccessControl.canonical_no_route_avoiding_seven
#print axioms InstitutionalAccessControl.pathEligibility1833_PARTIAL
#print axioms InstitutionalAccessControl.witness_1833
#print axioms InstitutionalAccessControl.pathway_not_eligibility_NEGATIVE
#print axioms InstitutionalAccessControl.eligibility_without_pathway_NEGATIVE
#print axioms InstitutionalAccessControl.eligibility_not_pathway_field_hollow
