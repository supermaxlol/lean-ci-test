/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InfluenceCentralityVsControl2011

/-!
# Institutional chokepoints and cut sets (Stage 2012, Wave VII)

Plan: identify critical gatekeepers and bottlenecks -- who
can deny access, and which sets of nodes every route must
pass through. This stage composes Stages 1830-1836
exactly: sequential composition (1830), alternative paths
(1831), conditional branches (1832), path eligibility
(1833), critical gate identification (1834), alternative
path resilience (1835) and gate network composition
(1836). The new content is the cut-set generalisation:
Stage 1834 removes one node; a cut set removes a list, and
a chokepoint is a critical gate read as a singleton cut.
No route, eligibility or criticality notion is redefined.

Overlap audit (exact): `removeNodes` iterates Stage 1829
`removeNode`; `IsCutSet` is Stage 1829 `Separates`
generalised from a node to a list, with the singleton
case proved equal in behaviour below; `Chokepoint` is an
abbreviation for Stage 1834 `CriticalGate`, a bridge name,
not a duplicate definition. Earlier scalar bottleneck
measures (gatekeeper margins, Herfindahl shares) measure
different objects and are not imported.

**Status: PARTIAL (conditional).** Cut structure proved
in-model for the canonical network; which real
institutions are chokepoints, and whether chokepoint
control is exercised or legitimate, are OPEN. Separation
is a route fact, not a control, rent or legitimacy fact
(Stages 2011, 2015 keep those apart). Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- Remove a list of nodes from a gate network, iterating
Stage 1829 `removeNode`. -/
def removeNodes {Node : Type*} (net : GateNetwork Node) :
    List Node → GateNetwork Node
  | [] => net
  | v :: rest => removeNodes (removeNode net v) rest

/-- A cut set for access from `s` to `t`: `t` is reachable
from `s`, but no route survives removing every node in the
set, so every route passes through the set. Generalises
Stage 1829 `Separates` from one node to a list. -/
def IsCutSet {Node : Type*} (net : GateNetwork Node)
    (cut : List Node) (s t : Node) : Prop :=
  NetReach net s t ∧ ¬ NetReach (removeNodes net cut) s t

/-- A minimal cut set: a cut set no proper sub-list of
which (removing one named member) is still a cut set. -/
def MinimalCutSet {Node : Type*} [DecidableEq Node]
    (net : GateNetwork Node) (cut : List Node)
    (s t : Node) : Prop :=
  IsCutSet net cut s t ∧
    ∀ v ∈ cut, ¬ IsCutSet net (cut.erase v) s t

/-- A chokepoint is a critical gate (Stage 1834): a gate
node separating entry from destination. Bridge name only;
the definition is Stage 1834's. -/
abbrev Chokepoint {Node : Type*} (net : GateNetwork Node)
    (v s t : Node) : Prop :=
  CriticalGate net v s t

/-- Singleton cut sets are separation: removing `[v]` is
removing `v`, so `IsCutSet net [v] s t` is Stage 1829
`Separates net v s t` by definition. Bridge theorem, not
a second separation notion. -/
theorem cutSet_singleton_iff_separates {Node : Type*}
    {net : GateNetwork Node} {v s t : Node} :
    IsCutSet net [v] s t ↔ Separates net v s t :=
  Iff.rfl

/-- Financing registration alone is a minimal cut set for
entry to market access, and verifier B alone is not a cut
set: an eligible route avoiding node 3 exists (Stage
1835 resilience), hence a route avoiding it exists (Stage
1833 eligibility implies pathway). -/
theorem financing_minimal_cut_verifier_not_cut :
    MinimalCutSet canonicalNetwork [7] 0 8 ∧
      ¬ IsCutSet canonicalNetwork [3] 0 8 ∧
      ¬ IsCutSet canonicalNetwork [] 0 8 := by
  refine ⟨⟨⟨canonical_reach_entry_market,
      canonical_no_route_avoiding_seven⟩, ?_⟩, ?_, ?_⟩
  · intro v hv hcut
    have hv7 : v = 7 := by
      simpa using hv
    subst hv7
    exact hcut.2 canonical_reach_entry_market
  · intro hcut
    exact hcut.2 (pathEligible_imp_pathway
      alternativePathResilience1835_PARTIAL.1)
  · intro hcut
    exact hcut.2 canonical_reach_entry_market

/-- Headline (PARTIAL as a stage, proved in-model),
composing Stages 1830-1836 on the canonical path:
sequential access over registration, recognition and
financing with a facility (1830); alternative access at
the verifier layer (1831); conditional financing is not
access now without a facility (1832); an eligible route
exists with a facility (1833); node 7 is the chokepoint
(1834); participation is resilient to removing verifier B
(1835); the composed network reaches market access
(1836); and `[7]` is a minimal cut set while `[3]` and
`[]` are not cut sets. -/
theorem institutionalChokepointsAndCutSets2012_PARTIAL :
    SequentialAccess (canonicalOutcome [canonicalFacility])
        [1, 5, 7] ∧
      AlternativeAccess (canonicalOutcome []) [2, 3, 4] ∧
      ¬ AccessNow (canonicalOutcome [] 7) ∧
      PathEligible canonicalNetwork
        (canonicalOutcome [canonicalFacility]) 0 8 ∧
      Chokepoint canonicalNetwork 7 0 8 ∧
      ResilientParticipation canonicalNetwork
        (canonicalOutcomeVerifiedA [canonicalFacility])
        3 0 8 ∧
      NetReach canonicalNetwork 0 8 ∧
      MinimalCutSet canonicalNetwork [7] 0 8 ∧
      ¬ IsCutSet canonicalNetwork [3] 0 8 := by
  refine ⟨sequentialGateComposition1830_PARTIAL.1,
    alternativeGatePaths1831_PARTIAL.2.2.1,
    conditionalGatePaths1832_PARTIAL.2.1,
    pathEligibility1833_PARTIAL.1,
    criticalGateIdentification1834_PARTIAL.1,
    alternativePathResilience1835_PARTIAL.1,
    gateNetworkComposition1836_PARTIAL.1,
    financing_minimal_cut_verifier_not_cut.1,
    financing_minimal_cut_verifier_not_cut.2.1⟩

/-- Witness (Test A): headline applied -- the farmer's
route passes the bank-operated chokepoint, and every
eligible route requires node 7 to approve (Stage 1834
identification criterion, composed). -/
theorem witness_2012 :
    Chokepoint canonicalNetwork 7 0 8 ∧
      financingGateSpec.institution = bank ∧
      MinimalCutSet canonicalNetwork [7] 0 8 ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome [])
        0 8 :=
  ⟨institutionalChokepointsAndCutSets2012_PARTIAL.2.2.2.2.1,
    criticalGateIdentification1834_PARTIAL.2.2.1,
    financing_minimal_cut_verifier_not_cut.1,
    criticalGateIdentification1834_PARTIAL.2.2.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypothesis: no bypass). One
bypass edge around financing registration destroys both
the chokepoint and the singleton cut set, while sequential
and alternative structure elsewhere is unchanged:
chokepoints are properties of route structure, destroyed
by a single alternative around the bottleneck. -/
theorem bypass_destroys_cut_NEGATIVE :
    Chokepoint canonicalNetwork 7 0 8 ∧
      ¬ Chokepoint canonicalNetworkWithBypass 7 0 8 ∧
      IsCutSet canonicalNetwork [7] 0 8 ∧
      ¬ IsCutSet canonicalNetworkWithBypass [7] 0 8 := by
  refine ⟨bypass_destroys_criticality_NEGATIVE.1,
    bypass_destroys_criticality_NEGATIVE.2,
    financing_minimal_cut_verifier_not_cut.1.1, ?_⟩
  intro hcut
  exact hcut.2 (by
    have h := bypass_destroys_criticality_NEGATIVE.2
    by_contra hnr
    exact h ⟨⟨hcut.1, hnr⟩, by decide⟩)

/-- Hollow audit (Test D): cut status is not a node field.
Node 7 is a chokepoint for entry to market access and not
for entry to insurance, which is reachable without it
(Stage 1834 hollow theorem, composed); the same node,
different destination, different verdict. -/
theorem cut_not_node_field_hollow :
    Chokepoint canonicalNetwork 7 0 8 ∧
      ¬ Chokepoint canonicalNetwork 7 0 6 ∧
      IsCutSet canonicalNetwork [7] 0 8 ∧
      ¬ IsCutSet canonicalNetwork [3] 0 8 :=
  ⟨criticality_not_node_field_hollow.1,
    criticality_not_node_field_hollow.2,
    financing_minimal_cut_verifier_not_cut.1.1,
    financing_minimal_cut_verifier_not_cut.2.1⟩

end PowerNetwork

#print axioms PowerNetwork.cutSet_singleton_iff_separates
#print axioms PowerNetwork.financing_minimal_cut_verifier_not_cut
#print axioms PowerNetwork.institutionalChokepointsAndCutSets2012_PARTIAL
#print axioms PowerNetwork.witness_2012
#print axioms PowerNetwork.bypass_destroys_cut_NEGATIVE
#print axioms PowerNetwork.cut_not_node_field_hollow
