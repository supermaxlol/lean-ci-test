/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RecognitionGateFoundation1820

/-!
# Gate network: directed typed graph of institutions and access routes
(Stage 1829)

Plan objective (Phase C, Networks of gates and access pathways):
represent institutions and access relationships as a directed typed
graph. Nodes carry a role and, where the node is a gate, the Phase A
`GateSpec` (Stage 1818) operated there; edges are typed
`sequentialRequirement | alternativeRoute | conditionalBranch |
referral | appealRoute`, so a required step, an alternative route, a
branch-dependent requirement, a referral and an appeal route are
different objects, not one untyped adjacency. Gate outcomes are the
five Phase A `GateOutcome` values produced by Stage 1818 `evaluate`;
no new outcome type is invented here, so Phase B gate semantics
(Stages 1821-1828, being drafted in parallel) compose by supplying
the outcome assignment, not by changing this network type.

One common path (plan Part VI.3): the canonical network extends the
Phase A path -- same farmer, herd, herd claim, canonical evidence,
rulebook V1, registry, bank and verifier. The farmer enters, registers,
is verified by one of three alternative verifiers, obtains ownership
recognition, insurance, then financing registration (the single
critical gate of Stage 1834), then market access. An appeal route
leaves the financing gate (Phase D owns its semantics; only the typed
route exists here).

Composition (exact): Stage 1818 `GateSpec` / `GateOutcome` /
`evaluate` / `evaluate_trace_complete`; Stage 1820
`recognition_gate_foundation_PARTIAL` lineage via import; common-path
`canonical_institutions_distinct`. Salvage from the superseded
index-based batch1829-1836 (remap verdict 0 keep as-is): the
`Reach` / `removeNode` / `Separates` / `bypass_not_separates`
substrate of `RoieNetworkTypes1829`, rebuilt here with typed edges
and gate-spec nodes on Phase A types; its duplicate
evidence/claim/validity types are dropped, not redefined. Earlier
base overlap checked and not duplicated: `RecognitionTransitions`
(Stage 1063) list-state reachability is a different relation (named
`NetReach` here, no identification claimed); production-network
modules (`NetworkResilience`, `IntegratedNetwork`) are material
input-output ontology, not institutional routes; `LedgerContestability`
(Stage 1510) is a scalar door total, not a route graph, and is not
imported.

**Status: PARTIAL.** The typed-network representation and reachability
substrate are proved in-model. The topology, roles and rulebooks are
supplied primitives specifying routes and rules, not outcomes; no
real institution, jurisdiction or adopting authority is represented,
and no material, epistemic or normative validity is claimed.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- Typed access relationship between two nodes. A sequential
requirement must be traversed in order; an alternative route is one
of several ways through a layer; a conditional branch is taken only
when a conditional decision imposes its requirement; a referral moves
the application to another authority; an appeal route carries a
challenge (Phase D semantics). Collapsing these kinds is the Stage
1829 NEGATIVE. -/
inductive EdgeKind where
  | sequentialRequirement
  | alternativeRoute
  | conditionalBranch
  | referral
  | appealRoute
  deriving DecidableEq, Repr

/-- Role of a network node. Only `gate` nodes carry a `GateSpec`;
entry and destination nodes are not decisions. -/
inductive NodeRole where
  | entryPoint
  | gate
  | destination
  | appealBody
  deriving DecidableEq, Repr

/-- A directed typed gate network over nodes `Node`: typed edges,
node roles, and the gate specification operated at each gate node
(`none` at non-gate nodes). All three components are supplied
primitives specifying routes and rules, not outcomes. -/
structure GateNetwork (Node : Type*) where
  edge : Node → Node → EdgeKind → Prop
  roleOf : Node → NodeRole
  gateOf : Node → Option GateSpec

/-- Reachability along typed routes of any kind. Institutional-formal
only: a route existing establishes neither eligibility (Stage 1833)
nor material condition, evidence truth or rule legitimacy. Named
`NetReach` to avoid identification with Stage 1816 pipeline `Reach`
and Stage 1063 list-state reachability. -/
inductive NetReach {Node : Type*} (net : GateNetwork Node) :
    Node → Node → Prop where
  | refl (a : Node) : NetReach net a a
  | step {a b c : Node} {k : EdgeKind} :
      net.edge a b k → NetReach net b c → NetReach net a c

theorem netReach_refl {Node : Type*} (net : GateNetwork Node)
    (a : Node) : NetReach net a a :=
  NetReach.refl a

theorem netReach_of_edge {Node : Type*} {net : GateNetwork Node}
    {a b : Node} {k : EdgeKind} (h : net.edge a b k) :
    NetReach net a b :=
  NetReach.step h (NetReach.refl b)

/-- Routes compose: reachability is transitive. -/
theorem netReach_trans {Node : Type*} {net : GateNetwork Node}
    {a b c : Node} (h₁ : NetReach net a b) (h₂ : NetReach net b c) :
    NetReach net a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step h _ ih => exact NetReach.step h (ih h₂)

/-- Adding edges never destroys a route. The converse is false:
removing a critical gate disconnects access (Stage 1834). -/
theorem netReach_mono {Node : Type*} {net net' : GateNetwork Node}
    {a c : Node}
    (hsub : ∀ x y k, net.edge x y k → net'.edge x y k)
    (h : NetReach net a c) : NetReach net' a c := by
  induction h with
  | refl _ => exact NetReach.refl _
  | step he _ ih => exact NetReach.step (hsub _ _ _ he) ih

/-- Invariant preservation along routes: if every typed edge
preserves `P` and `P` holds at the start, it holds at every reachable
node. Workhorse for non-reachability NEGATIVEs. -/
theorem netReach_preserves {Node : Type*} {net : GateNetwork Node}
    {a c : Node} {P : Node → Prop}
    (hP : ∀ x y k, P x → net.edge x y k → P y)
    (h : NetReach net a c) (ha : P a) : P c := by
  induction h with
  | refl _ => exact ha
  | step he _ ih => exact ih (hP _ _ _ ha he)

/-- The network with one node removed: every edge incident to `v` is
deleted, roles and gate specifications unchanged. This models gate
failure or withdrawal for Stages 1834-1835; it does not model the
institution ceasing to exist materially. -/
def removeNode {Node : Type*} (net : GateNetwork Node) (v : Node) :
    GateNetwork Node where
  edge := fun a b k => net.edge a b k ∧ a ≠ v ∧ b ≠ v
  roleOf := net.roleOf
  gateOf := net.gateOf

/-- A route avoiding `v` is a route in the original network. -/
theorem netReach_removeNode_imp {Node : Type*} {net : GateNetwork Node}
    {v a c : Node} (h : NetReach (removeNode net v) a c) :
    NetReach net a c :=
  netReach_mono (fun x y k he =>
    (he : net.edge x y k ∧ x ≠ v ∧ y ≠ v).1) h

/-- `v` separates `s` from `t`: `t` is reachable from `s`, but no
route survives removing `v`, so every route passes through `v`.
Separation is a route fact, not a control, power or legitimacy fact
(Stages 1834, 1851 keep those apart). -/
def Separates {Node : Type*} (net : GateNetwork Node)
    (v s t : Node) : Prop :=
  NetReach net s t ∧ ¬ NetReach (removeNode net v) s t

/-- A direct bypass edge destroys separation. Salvaged in substance
from the superseded batch substrate and re-proved over typed edges. -/
theorem bypass_not_separates {Node : Type*} {net : GateNetwork Node}
    {v s t : Node} {k : EdgeKind} (he : net.edge s t k)
    (hs : s ≠ v) (ht : t ≠ v) : ¬ Separates net v s t :=
  fun h => h.2 (netReach_of_edge ⟨he, hs, ht⟩)

/-! ## The canonical network on the Phase A common path

Node identifiers: 0 entry, 1 business registration, 2/3/4 alternative
ownership verifiers, 5 ownership recognition, 6 insurance,
7 financing registration, 8 market access (destination),
9 appeal body. -/

/-- Canonical registration gate: registry-operated, market-admission
action, rulebook V1. -/
def registrationGateSpec : GateSpec :=
  ⟨⟨3⟩, registry, rulebookV1, Action.marketAdmission⟩

/-- Canonical verifier gate A: verifier-operated ownership check. -/
def verifierAGateSpec : GateSpec :=
  ⟨⟨4⟩, verifierInst, rulebookV1, Action.ownershipRecognition⟩

/-- Canonical verifier gate B: same institution and rulebook as A,
a distinct gate instance -- alternatives are routes, not copies of
one decision. -/
def verifierBGateSpec : GateSpec :=
  ⟨⟨5⟩, verifierInst, rulebookV1, Action.ownershipRecognition⟩

/-- Canonical verifier gate C. -/
def verifierCGateSpec : GateSpec :=
  ⟨⟨6⟩, verifierInst, rulebookV1, Action.ownershipRecognition⟩

/-- Canonical insurance gate, operated by a fourth institution. -/
def insuranceGateSpec : GateSpec :=
  ⟨⟨7⟩, ⟨4⟩, rulebookV1, Action.marketAdmission⟩

/-- Canonical facility the bank may grant over the herd claim
(Stage 1817 object; granting it is the bank's separate decision). -/
def canonicalFacility : Facility := ⟨bank, herdClaim, 6⟩

/-- Typed edges of the canonical network. Sequential spine
entry → registration → recognition → insurance → financing
registration → market access, with three alternative verifier routes
between registration and recognition, a conditional branch from the
financing gate back to the insurance/facility requirement, a referral
from the pending verifier, and an appeal route from the financing
gate. -/
def canonicalEdges : List (Nat × Nat × EdgeKind) :=
  [(0, 1, EdgeKind.sequentialRequirement),
   (1, 2, EdgeKind.alternativeRoute),
   (1, 3, EdgeKind.alternativeRoute),
   (1, 4, EdgeKind.alternativeRoute),
   (2, 5, EdgeKind.sequentialRequirement),
   (3, 5, EdgeKind.sequentialRequirement),
   (4, 5, EdgeKind.sequentialRequirement),
   (5, 6, EdgeKind.sequentialRequirement),
   (6, 7, EdgeKind.sequentialRequirement),
   (7, 8, EdgeKind.sequentialRequirement),
   (7, 6, EdgeKind.conditionalBranch),
   (2, 9, EdgeKind.referral),
   (7, 9, EdgeKind.appealRoute)]

/-- Gate specification at each canonical node; entry, destination
and appeal body carry no gate decision in this phase. -/
def canonicalGateOf : Nat → Option GateSpec
  | 1 => some registrationGateSpec
  | 2 => some verifierAGateSpec
  | 3 => some verifierBGateSpec
  | 4 => some verifierCGateSpec
  | 5 => some recognitionGateSpec
  | 6 => some insuranceGateSpec
  | 7 => some financingGateSpec
  | _ => none

/-- Role at each canonical node. -/
def canonicalRoleOf : Nat → NodeRole
  | 0 => NodeRole.entryPoint
  | 8 => NodeRole.destination
  | 9 => NodeRole.appealBody
  | _ => NodeRole.gate

/-- The canonical gate network. -/
def canonicalNetwork : GateNetwork Nat where
  edge := fun a b k => (a, b, k) ∈ canonicalEdges
  roleOf := canonicalRoleOf
  gateOf := canonicalGateOf

/-- Canonical gate outcomes, computed by Stage 1818 `evaluate` on
common-path evidence variants, never supplied as bare outcomes:
registration, verifier B, recognition and insurance approve on
canonical evidence; verifier A pends on unverified evidence; verifier
C denies on compromised integrity; financing registration is
conditional with no facility and approved once the bank grants
`canonicalFacility`. Entry, destination and appeal body are not gate
decisions; `approved` there is the no-gate convention recorded in
the stage note, and `canonicalGateOf` distinguishes them. -/
def canonicalOutcome (facilities : List Facility) : Nat → GateOutcome
  | 1 => (evaluate registrationGateSpec herdClaim canonicalEvidence
      facilities 10).outcome
  | 2 => (evaluate verifierAGateSpec herdClaim
      { canonicalEvidence with
        verification := VerificationStatus.unverified }
      facilities 10).outcome
  | 3 => (evaluate verifierBGateSpec herdClaim canonicalEvidence
      facilities 10).outcome
  | 4 => (evaluate verifierCGateSpec herdClaim
      { canonicalEvidence with integrity := IntegrityStatus.compromised }
      facilities 10).outcome
  | 5 => (evaluate recognitionGateSpec herdClaim canonicalEvidence
      facilities 10).outcome
  | 6 => (evaluate insuranceGateSpec herdClaim canonicalEvidence
      facilities 10).outcome
  | 7 => (evaluate financingGateSpec herdClaim canonicalEvidence
      facilities 10).outcome
  | _ => GateOutcome.approved

/-- Variant assignment in which verifier A's evidence has been
verified, so A approves; every other node keeps its canonical
outcome. Used by Stage 1835 resilience: an alternative route
preserves participation only when the alternative itself is eligible. -/
def canonicalOutcomeVerifiedA (facilities : List Facility) :
    Nat → GateOutcome
  | 2 => (evaluate verifierAGateSpec herdClaim canonicalEvidence
      facilities 10).outcome
  | n => canonicalOutcome facilities n

/-- The canonical outcome profile, computed: pending, approved and
denied alternatives at the verifier layer; conditional financing
without a facility, approved with one. -/
theorem canonical_outcome_profile :
    canonicalOutcome [] 1 = GateOutcome.approved ∧
      canonicalOutcome [] 2 = GateOutcome.pending ∧
      canonicalOutcome [] 3 = GateOutcome.approved ∧
      canonicalOutcome [] 4 = GateOutcome.denied ∧
      canonicalOutcome [] 5 = GateOutcome.approved ∧
      canonicalOutcome [] 6 = GateOutcome.approved ∧
      canonicalOutcome [] 7 = GateOutcome.conditional ∧
      canonicalOutcome [canonicalFacility] 7 = GateOutcome.approved ∧
      canonicalOutcomeVerifiedA [] 2 = GateOutcome.approved := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Canonical edge membership, unfolded once for decidable checks. -/
theorem canonical_edge {a b : Nat} {k : EdgeKind}
    (h : (a, b, k) ∈ canonicalEdges) :
    canonicalNetwork.edge a b k :=
  h

/-- A route from entry to market access exists in the canonical
network, through verifier B. -/
theorem canonical_reach_entry_market :
    NetReach canonicalNetwork 0 8 :=
  @NetReach.step Nat canonicalNetwork 0 1 8
    EdgeKind.sequentialRequirement (canonical_edge (by decide))
    (@NetReach.step Nat canonicalNetwork 1 3 8
      EdgeKind.alternativeRoute (canonical_edge (by decide))
      (@NetReach.step Nat canonicalNetwork 3 5 8
        EdgeKind.sequentialRequirement (canonical_edge (by decide))
        (@NetReach.step Nat canonicalNetwork 5 6 8
          EdgeKind.sequentialRequirement (canonical_edge (by decide))
          (@NetReach.step Nat canonicalNetwork 6 7 8
            EdgeKind.sequentialRequirement (canonical_edge (by decide))
            (@NetReach.step Nat canonicalNetwork 7 8 8
              EdgeKind.sequentialRequirement (canonical_edge (by decide))
              (NetReach.refl 8))))))

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
network is a directed typed graph on the Phase A common path --
entry reaches market access; the verifier layer is reached by
alternative-route edges and the financing step by a sequential edge;
the financing node carries the bank's `financingGateSpec` and the
recognition node the registry's `recognitionGateSpec`, distinct
institutions; and the financing gate's decision carries a complete
Stage 1818 trace. -/
theorem gateNetwork1829_PARTIAL :
    NetReach canonicalNetwork 0 8 ∧
      canonicalNetwork.edge 1 3 EdgeKind.alternativeRoute ∧
      canonicalNetwork.edge 7 8 EdgeKind.sequentialRequirement ∧
      canonicalNetwork.edge 7 9 EdgeKind.appealRoute ∧
      canonicalNetwork.gateOf 7 = some financingGateSpec ∧
      canonicalNetwork.gateOf 5 = some recognitionGateSpec ∧
      canonicalNetwork.roleOf 0 = NodeRole.entryPoint ∧
      canonicalNetwork.roleOf 8 = NodeRole.destination ∧
      registry ≠ bank ∧
      TraceComplete financingGateSpec
        (evaluate financingGateSpec herdClaim canonicalEvidence [] 10) :=
  ⟨canonical_reach_entry_market, canonical_edge (by decide),
    canonical_edge (by decide), canonical_edge (by decide),
    rfl, rfl, rfl, rfl, canonical_institutions_distinct.1,
    (evaluate_trace_complete financingGateSpec herdClaim
      canonicalEvidence [] 10).1⟩

/-- Witness (Test A): headline applied on the common path, with the
computed outcome profile at the alternative verifier layer. -/
theorem witness_1829 :
    NetReach canonicalNetwork 0 8 ∧
      canonicalOutcome [] 2 = GateOutcome.pending ∧
      canonicalOutcome [] 3 = GateOutcome.approved ∧
      canonicalOutcome [] 4 = GateOutcome.denied ∧
      canonicalOutcome [] 7 = GateOutcome.conditional :=
  ⟨gateNetwork1829_PARTIAL.1, canonical_outcome_profile.2.1,
    canonical_outcome_profile.2.2.1, canonical_outcome_profile.2.2.2.1,
    canonical_outcome_profile.2.2.2.2.2.2.1⟩

/-- Collapsing every edge kind to sequential requirement: the untyped
graph. -/
def collapseEdgeKind : EdgeKind → EdgeKind :=
  fun _ => EdgeKind.sequentialRequirement

/-- NEGATIVE (Test B, dropped hypothesis: edge typing). Collapse the
kinds and an alternative route becomes indistinguishable from a
sequential requirement, although in the canonical network registration
reaches verifier B by an alternative edge and by no sequential edge:
the untyped graph destroys exactly the distinction Stages 1830-1831
are built on. Same network, one distinction dropped. -/
theorem untyped_collapse_NEGATIVE :
    collapseEdgeKind EdgeKind.alternativeRoute =
        collapseEdgeKind EdgeKind.sequentialRequirement ∧
      EdgeKind.alternativeRoute ≠ EdgeKind.sequentialRequirement ∧
      canonicalNetwork.edge 1 3 EdgeKind.alternativeRoute ∧
      ¬ canonicalNetwork.edge 1 3 EdgeKind.sequentialRequirement := by
  refine ⟨rfl, by decide, canonical_edge (by decide), ?_⟩
  intro h
  exact absurd h (by decide :
    ¬ ((1, 3, EdgeKind.sequentialRequirement) ∈ canonicalEdges))

/-- Hollow audit (Test D): network structure alone does not determine
access. The same canonical network and the same route coexist with a
conditional financing outcome (no facility) and an approved one
(facility granted): the headline is a representation theorem, and no
access conclusion is read off a supplied field. -/
theorem network_not_outcome_hollow :
    NetReach canonicalNetwork 0 8 ∧
      canonicalOutcome [] 7 = GateOutcome.conditional ∧
      canonicalOutcome [canonicalFacility] 7 = GateOutcome.approved ∧
      GateOutcome.conditional ≠ GateOutcome.approved :=
  ⟨canonical_reach_entry_market, canonical_outcome_profile.2.2.2.2.2.2.1,
    canonical_outcome_profile.2.2.2.2.2.2.2.1, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.netReach_trans
#print axioms InstitutionalAccessControl.netReach_mono
#print axioms InstitutionalAccessControl.netReach_preserves
#print axioms InstitutionalAccessControl.bypass_not_separates
#print axioms InstitutionalAccessControl.canonical_outcome_profile
#print axioms InstitutionalAccessControl.gateNetwork1829_PARTIAL
#print axioms InstitutionalAccessControl.witness_1829
#print axioms InstitutionalAccessControl.untyped_collapse_NEGATIVE
#print axioms InstitutionalAccessControl.network_not_outcome_hollow
