/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerTaxonomyCapstone1968
import PowerConversionCapstone2008
import GateNetworkComposition1836
import RecursivePoliticalEconomyCapstone1880

/-!
# Multilayer power network (Stage 2009, Wave VII)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave VII
2009-2016, read verbatim entire with
ROIE_SPECIFICATION.md): build networks of actors, assets,
institutions, rules and dependencies. Part III.4: a typed,
multi-layer network -- nodes are people, institutions,
assets, data, rules and infrastructure; relationships are
owns, controls, finances, observes, attests, classifies,
verifies, recognises, authorises, enforces, audits,
appeals, amends, coordinates and depends on; relationship
properties include substitutability, contestability and
revocability. Different relationships have different
meanings: one institution owning a database, operating a
verification service, setting a standard and authorising
access is four different edges, not one adjacency.

Item-by-item confirmation for this wave: 2009 multilayer
network with typed edges, 2010 dependency asymmetry and
outside options, 2011 centrality is not control, 2012
chokepoints and cut sets composing Stages 1830-1836, 2013
domain-specific concentration, 2014 cross-domain
concentration as a profile with no total score, 2015
institutional capture and rent extraction composing Stage
1867 and Stages 1873-1880, 2016 capstone. Wave objective:
model power as a network of relationships rather than
simply a property of individual actors, distinguishing who
connects actors, who owns infrastructure, who controls the
rules, who can deny access, who can replace a service, who
has viable alternatives and who can challenge a decision.
Part V: shared 1813-1960 objects only -- the same Actor,
Institution, Asset, Claim, RuleVersion and gate network;
no second identity, gate, contract or authority system.
Part VII closure per stage: positive witness, same-model
NEGATIVE dropping one named hypothesis, composition using
earlier theorems in proof, hollow audit, plus causal
discipline (network position is not causal control, Stage
2011) and the empirical boundary (no real network claimed).

Overlap audit (exact): nodes reuse Stage 1961
`PowerObject` (farmerObj, herdObj, bankObj, ruleObj1) and
domains reuse Stage 1963 `PowerDomain`; the gate route
network is Stage 1829 `canonicalNetwork` composed through
Stage 1836, bridged to power relations by the explicit map
`relKindOfGateEdge` below, not identified with it (a gate
route kind is not a power relation). Stage 1963
`PowerRelation` is a single holder-target-domain-mechanism
tuple; a typed edge here adds relationship kind and the
Part III.4 properties, and a list of edges is the network
-- bridge, not duplicate. Cross-wave join (rewire 7.6,
done): the Stage 2008 conversion capstone is imported here
and its headline composed at Stage 2016 as final conjunct;
the Stage 1968 taxonomy capstone, Stage 1836 gate-network
composition and Stage 1880 recursive political-economy
capstone remain imported. Conversion names are qualified
`PowerConversion.` where they would collide with Wave I
profile names.

**Status: PARTIAL (conditional).** Typed multilayer
representation proved in-model; topology, edge list and
properties are supplied primitives specifying relationships,
not outcomes; no real actor's network, material magnitude,
causal effect or normative legitimacy is established.
Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace PowerNetwork

open InstitutionalAccessControl PowerArchitecture

/-- Typed power relationship kinds (plan Part III.4). Each
kind is a different meaning; collapsing them is this
stage's NEGATIVE, as collapsing gate edge kinds was Stage
1829's. -/
inductive RelKind where
  | owns
  | controls
  | finances
  | observes
  | attests
  | classifies
  | verifies
  | recognises
  | authorises
  | enforces
  | audits
  | appeals
  | amends
  | coordinates
  | dependsOn
  deriving DecidableEq, Repr

/-- One typed edge of the multilayer network: source and
target are Stage 1961 power objects, the relationship kind
and Stage 1963 domain are separate coordinates, and
substitutability, contestability and revocability are the
plan's relationship properties. -/
structure TypedEdge where
  source : PowerObject
  target : PowerObject
  kind : RelKind
  domain : PowerDomain
  substitutable : Bool
  contestable : Bool
  revocable : Bool
  deriving DecidableEq, Repr

/-- Registry as a power object, over the existing
institution (Part V: no second identity system). -/
def registryObj : PowerObject :=
  PowerObject.institutionObj registry

/-- Verifier institution as a power object. -/
def verifierObj : PowerObject :=
  PowerObject.institutionObj verifierInst

/-- Rule authority as a power object. -/
def ruleAuthorityObj : PowerObject :=
  PowerObject.institutionObj ruleAuthority

/-- Auditor institution as a power object. -/
def auditorObj : PowerObject :=
  PowerObject.institutionObj auditorInst

/-- Canonical multilayer edges on the common path. The bank
finances, classifies and authorises the farmer: three
different edges between the same pair, in two domains.
The verifier attests, observes, verifies and classifies
the herd: four edges, none of them authorisation (Stage
2011). The farmer owns the herd, depends on the bank and
appeals to the rule authority. -/
def canonicalTypedEdges : List TypedEdge :=
  [⟨bankObj, farmerObj, RelKind.finances,
      PowerDomain.financial, false, true, true⟩,
   ⟨bankObj, farmerObj, RelKind.classifies,
      PowerDomain.classificatory, false, true, true⟩,
   ⟨bankObj, farmerObj, RelKind.authorises,
      PowerDomain.financial, false, true, true⟩,
   ⟨verifierObj, herdObj, RelKind.attests,
      PowerDomain.verification, true, true, true⟩,
   ⟨verifierObj, herdObj, RelKind.observes,
      PowerDomain.observational, true, true, true⟩,
   ⟨verifierObj, herdObj, RelKind.verifies,
      PowerDomain.verification, true, true, true⟩,
   ⟨verifierObj, herdObj, RelKind.classifies,
      PowerDomain.classificatory, true, true, true⟩,
   ⟨registryObj, herdObj, RelKind.recognises,
      PowerDomain.ownership, false, true, true⟩,
   ⟨farmerObj, herdObj, RelKind.owns,
      PowerDomain.ownership, false, false, false⟩,
   ⟨ruleAuthorityObj, ruleObj1, RelKind.amends,
      PowerDomain.constitutionalRulemaking, false, true,
      true⟩,
   ⟨auditorObj, bankObj, RelKind.audits,
      PowerDomain.verification, true, true, true⟩,
   ⟨farmerObj, bankObj, RelKind.dependsOn,
      PowerDomain.financial, false, true, true⟩,
   ⟨farmerObj, ruleAuthorityObj, RelKind.appeals,
      PowerDomain.legalContractual, false, true, false⟩]

/-- Edges of one relationship kind, counted from the list. -/
def countKind (k : RelKind) : List TypedEdge → Nat
  | [] => 0
  | e :: rest =>
      (if e.kind = k then 1 else 0) + countKind k rest

/-- Edges sourced at one node: out-degree in the typed
network, used for centrality in Stage 2011. -/
def countSource (o : PowerObject) : List TypedEdge → Nat
  | [] => 0
  | e :: rest =>
      (if e.source = o then 1 else 0) + countSource o rest

/-- Bridge map from Stage 1829 gate route kinds to power
relationship kinds. A map for composition, not an
identification: a sequential gate requirement is a
dependency of access on that gate, an appeal route carries
an appeal, but gate routes and power relations remain
different ontologies (translation loss recorded in the
stage note). -/
def relKindOfGateEdge : EdgeKind → RelKind
  | EdgeKind.sequentialRequirement => RelKind.dependsOn
  | EdgeKind.alternativeRoute => RelKind.coordinates
  | EdgeKind.conditionalBranch => RelKind.authorises
  | EdgeKind.referral => RelKind.recognises
  | EdgeKind.appealRoute => RelKind.appeals

/-- Headline (PARTIAL as a stage, proved in-model): the
canonical network is multilayer and typed -- the bank
holds three distinct relationship kinds over the farmer
across two domains, the verifier holds four edges over
the herd, the farmer owns the herd while depending on the
bank, the gate network route entry to market access
composes from Stage 1836, the canonical appeal route
bridges to an appeals relation, and the bank's Stage 1968
domain profile spans financial and classificatory. -/
theorem multilayerPowerNetwork2009_PARTIAL :
    canonicalTypedEdges.length = 13 ∧
      countSource bankObj canonicalTypedEdges = 3 ∧
      countSource verifierObj canonicalTypedEdges = 4 ∧
      countKind RelKind.authorises canonicalTypedEdges = 1 ∧
      countKind RelKind.appeals canonicalTypedEdges = 1 ∧
      NetReach canonicalNetwork 0 8 ∧
      canonicalNetwork.edge 7 9 EdgeKind.appealRoute ∧
      relKindOfGateEdge EdgeKind.appealRoute =
        RelKind.appeals ∧
      PowerDomain.financial ∈ bankProfile ∧
      PowerDomain.classificatory ∈ bankProfile ∧
      herdClaim.claimant = farmer ∧
      herdClaim.asset = herd := by
  refine ⟨rfl, by decide, by decide, by decide, by decide,
    gateNetworkComposition1836_PARTIAL.1,
    gateNetwork1829_PARTIAL.2.2.2.1, rfl, by decide, by decide,
    rfl, rfl⟩

/-- Witness (Test A): headline applied on the common path --
bank authorisation edge present with no substitute but
contestable and revocable, verifier attestation edge
substitutable, farmer appeal edge present. -/
theorem witness_2009 :
    ⟨bankObj, farmerObj, RelKind.authorises,
        PowerDomain.financial, false, true, true⟩ ∈
      canonicalTypedEdges ∧
    ⟨verifierObj, herdObj, RelKind.attests,
        PowerDomain.verification, true, true, true⟩ ∈
      canonicalTypedEdges ∧
    ⟨farmerObj, ruleAuthorityObj, RelKind.appeals,
        PowerDomain.legalContractual, false, true, false⟩ ∈
      canonicalTypedEdges ∧
    NetReach canonicalNetwork 0 8 :=
  ⟨by decide, by decide, by decide,
    multilayerPowerNetwork2009_PARTIAL.2.2.2.2.2.1⟩

/-- Collapsing every relationship kind to dependency: the
untyped network. -/
def collapseRelKind (_ : RelKind) : RelKind :=
  RelKind.dependsOn

/-- NEGATIVE (Test B, dropped hypothesis: edge typing).
Collapse the kinds and financing, classifying and
authorising the farmer become indistinguishable, although
in the typed network they are three different edges and
only one authorisation edge exists in the whole network:
the untyped graph destroys exactly the distinction Stages
2010-2012 are built on. Same nodes, one distinction
dropped. -/
theorem untyped_power_collapse_NEGATIVE :
    collapseRelKind RelKind.finances =
        collapseRelKind RelKind.authorises ∧
      RelKind.finances ≠ RelKind.authorises ∧
      RelKind.classifies ≠ RelKind.authorises ∧
      countKind RelKind.authorises canonicalTypedEdges = 1 ∧
      countSource bankObj canonicalTypedEdges = 3 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Hollow audit (Test D): edge facts are computed from the
list, not supplied fields. Changing the kind of the bank's
authorisation edge changes the authorisation count, and
changing its substitutability changes membership, while
source, target and domain stay fixed. -/
theorem typed_edge_not_supplied_hollow :
    countKind RelKind.authorises
        [⟨bankObj, farmerObj, RelKind.finances,
          PowerDomain.financial, false, true, true⟩] = 0 ∧
      countKind RelKind.authorises canonicalTypedEdges = 1 ∧
      ⟨bankObj, farmerObj, RelKind.authorises,
          PowerDomain.financial, true, true, true⟩ ∉
        canonicalTypedEdges := by
  refine ⟨by decide, by decide, by decide⟩

/-- Bridge witness (Test A): Stage 2008 conversion headline
applied -- material channel converts -- beside the bank's
three typed edges on the same path. -/
theorem conversion2008_network_bridge_witness :
    PowerConversion.Converts
        PowerConversion.materialFinancialChannel ∧
      countSource bankObj canonicalTypedEdges = 3 ∧
      PowerDomain.financial ∈ bankProfile :=
  ⟨PowerConversion.powerConversionCapstone2008_PARTIAL.1,
    multilayerPowerNetwork2009_PARTIAL.2.1,
    multilayerPowerNetwork2009_PARTIAL.2.2.2.2.2.2.2.2.1⟩

/-- Bridge NEGATIVE (Test B, dropped hypotheses named:
channel unblocked leg, edge typing). Same model: blocked
wealth channel converts nothing; collapsed kinds identify
financing with authorising. -/
theorem conversion2008_network_bridge_NEGATIVE :
    PowerConversion.channelGain
        PowerConversion.wealthRuleChannel = 0 ∧
      collapseRelKind RelKind.finances =
        collapseRelKind RelKind.authorises ∧
      RelKind.finances ≠ RelKind.authorises :=
  ⟨PowerConversion.powerConversionCapstone2008_PARTIAL.2.1,
    untyped_power_collapse_NEGATIVE.1,
    untyped_power_collapse_NEGATIVE.2.1⟩

/-- Bridge hollow audit (Test D): gain flips with the
unblocked leg and authorisation count flips with edge kind,
holder, nodes and domain fixed. -/
theorem conversion2008_network_bridge_hollow :
    PowerConversion.channelGain
        PowerConversion.materialFinancialChannel = 4 ∧
      PowerConversion.channelGain
          { PowerConversion.materialFinancialChannel with
            unblocked := false } = 0 ∧
      countKind RelKind.authorises canonicalTypedEdges = 1 :=
  ⟨PowerConversion.gain_not_amount_hollow.1,
    PowerConversion.gain_not_amount_hollow.2.1,
    typed_edge_not_supplied_hollow.2.1⟩

end PowerNetwork

#print axioms PowerNetwork.conversion2008_network_bridge_witness
#print axioms PowerNetwork.conversion2008_network_bridge_NEGATIVE
#print axioms PowerNetwork.conversion2008_network_bridge_hollow
#print axioms PowerNetwork.multilayerPowerNetwork2009_PARTIAL
#print axioms PowerNetwork.witness_2009
#print axioms PowerNetwork.untyped_power_collapse_NEGATIVE
#print axioms PowerNetwork.typed_edge_not_supplied_hollow
