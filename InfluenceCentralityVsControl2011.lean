/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerDependencyAsymmetry2010

/-!
# Influence centrality versus control (Stage 2011, Wave VII)

Plan: distinguish network centrality, influence and actual
control. A highly connected actor is not necessarily the
actor controlling a network: a platform may be central
because many participants use it, while another
organisation controls the standards, identity system or
settlement infrastructure on which it depends; a government
may be the formal authority but depend on private providers
for data and implementation. Part VII negative test, named
in the plan: a central network position does not
automatically give control. ROIE Section 9.5 states the
same discipline: network centrality alone does not prove
control, and causal influence is distinguished from network
position (Section 10.2).

In-model instance: the verifier is the most connected
source in the Stage 2009 typed network (four edges over
the herd: attests, observes, verifies, classifies) and
controls no authorisation and no critical gate -- removing
verifier B leaves an eligible route (Stages 1834-1835).
The bank sources fewer edges (three) and holds the sole
authorisation edge and the critical financing gate. Degree
centrality and control rank the two in opposite orders.

Overlap audit (exact): centrality is counted from Stage
2009 `countSource` over `canonicalTypedEdges`; control is
Stage 1834 `CriticalGate` plus the authorisation edge,
composed, not redefined. Stage 1851 gatekeeper
concentration and Stage 1866 gate counts measure
assignment shares, a different ontology from degree, and
are bridged in Stages 2013-2014, not identified here. No
centrality measure existed in the base to duplicate.

**Status: PARTIAL (conditional).** The separation is
proved in-model for degree centrality on the canonical
typed network; other centrality notions, realised
influence and causal effects are OPEN. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- Whether a node sources an authorisation edge in a typed
edge list: the deny-access capability, computed from the
list. -/
def hasAuthoriseEdge (o : PowerObject) :
    List TypedEdge → Bool
  | [] => false
  | e :: rest =>
      (e.source = o && e.kind = RelKind.authorises) ||
        hasAuthoriseEdge o rest

/-- Degree centrality in the typed network: edges sourced
at the node (Stage 2009 count). Centrality is a position
fact only; it carries no control conclusion. -/
def centrality (o : PowerObject) : Nat :=
  countSource o canonicalTypedEdges

/-- Headline (PARTIAL as a stage, proved in-model):
centrality ranks the verifier above the bank (four edges
against three), while control ranks them oppositely --
the bank holds the sole authorisation edge and the
critical financing gate, the verifier holds no
authorisation edge and verifier B is not a critical gate.
Centrality is not control, on the same network. -/
theorem influenceCentralityVsControl2011_PARTIAL :
    centrality bankObj < centrality verifierObj ∧
      centrality verifierObj = 4 ∧
      centrality bankObj = 3 ∧
      hasAuthoriseEdge bankObj canonicalTypedEdges = true ∧
      hasAuthoriseEdge verifierObj canonicalTypedEdges =
        false ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetwork 3 0 8 := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, criticalGateIdentification1834_PARTIAL.1,
    verifier_not_critical⟩

/-- Witness (Test A): headline applied -- the central
verifier attests the herd while the less central bank
authorises the farmer and operates the critical gate. -/
theorem witness_2011 :
    centrality bankObj < centrality verifierObj ∧
      hasAuthoriseEdge bankObj canonicalTypedEdges = true ∧
      financingGateSpec.institution = bank ∧
      ResilientParticipation canonicalNetwork
        (canonicalOutcomeVerifiedA [canonicalFacility])
        3 0 8 :=
  ⟨influenceCentralityVsControl2011_PARTIAL.1, by decide,
    criticalGateIdentification1834_PARTIAL.2.2.1,
    alternativePathResilience1835_PARTIAL.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: no bypass).
Centrality is unchanged when a bypass edge is added around
financing registration, but the bank's criticality -- its
control -- is destroyed (Stage 1834): same position, no
control. And the most central node never had control to
lose. Position does not entail control in either
direction. -/
theorem centrality_not_control_NEGATIVE :
    centrality bankObj < centrality verifierObj ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      ¬ CriticalGate canonicalNetworkWithBypass 7 0 8 ∧
      hasAuthoriseEdge verifierObj canonicalTypedEdges =
        false ∧
      ¬ CriticalGate canonicalNetwork 3 0 8 := by
  refine ⟨influenceCentralityVsControl2011_PARTIAL.1,
    bypass_destroys_criticality_NEGATIVE.1,
    bypass_destroys_criticality_NEGATIVE.2, by decide,
    verifier_not_critical⟩

/-- Hollow audit (Test D): control facts are computed, not
supplied. Adding one authorisation edge sourced at the
verifier flips its deny-access capability while its
centrality in the canonical network is untouched, and
removing the bank's edges removes its authorisation. -/
theorem control_not_centrality_field_hollow :
    hasAuthoriseEdge verifierObj
        (⟨verifierObj, farmerObj, RelKind.authorises,
          PowerDomain.financial, false, true, true⟩ ::
          canonicalTypedEdges) = true ∧
      hasAuthoriseEdge verifierObj canonicalTypedEdges =
        false ∧
      hasAuthoriseEdge bankObj [] = false ∧
      centrality verifierObj = 4 := by
  refine ⟨by decide, by decide, rfl, by decide⟩

end PowerNetwork

#print axioms PowerNetwork.influenceCentralityVsControl2011_PARTIAL
#print axioms PowerNetwork.witness_2011
#print axioms PowerNetwork.centrality_not_control_NEGATIVE
#print axioms PowerNetwork.control_not_centrality_field_hollow
