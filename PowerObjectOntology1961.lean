/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AuthorityCapabilityMatrix1845

/-!
# Power object ontology (Stage 1961, Wave I)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave I): define the objects
over which power can operate -- actors, groups, institutions,
resources, rules, states and outcomes -- as distinct object kinds
over the one canonical path, so later stages never collapse an
actor into a resource, a rule into a state, or an outcome into an
exercise. Part I distinctions govern the whole wave: resource,
capability, authority, exercise, effect and outcome are separate
concepts and none is defined as another.

Overlap audit (exact): reuses Stage 1813-1820 common
`Actor`/`Institution`/`Asset`/`RuleVersion`/`farmer`/`registry`/
`bank`/`herd`/`ruleV1`/`herdClaim` and theorems
`canonical_claim_grounded`/`canonical_institutions_distinct`, and
Stage 1845 `Power` (the nine institutional functions),
`Controls`, `canonicalMatrix`, `ruleAuthority`. No second Actor,
Institution, Asset or RuleVersion is defined. Name collision
recorded: Stage 1845 `Power` names nine pipeline functions; this
wave's 16 domains (Stage 1963) are a different type
(`PowerDomain`), bridged, never identified with `Power`.

**Status: PARTIAL.** Stipulative ontology in-model; which real
entities the kinds adequately represent is OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main; not a tagged release.
-/

namespace PowerArchitecture

open InstitutionalAccessControl

/-- Kind of object power can operate over (plan Stage 1961 list). -/
inductive PowerObjectKind where
  | actorKind
  | groupKind
  | institutionKind
  | resourceKind
  | ruleKind
  | stateKind
  | outcomeKind
  deriving DecidableEq, Repr

/-- An object of power, tagged by kind. The payloads reuse the
canonical `Actor`, `Institution`, `Asset` and `RuleVersion`
types; states and outcomes are model indices, distinct from the
exercises and effects defined in Stages 1965-1966. -/
inductive PowerObject where
  | actorObj (a : Actor)
  | groupObj (members : List Actor)
  | institutionObj (i : Institution)
  | resourceObj (r : Asset)
  | ruleObj (v : RuleVersion)
  | stateObj (s : Nat)
  | outcomeObj (o : Nat)
  deriving DecidableEq, Repr

/-- The kind tag of an object, computed from its constructor. -/
def objectKind : PowerObject → PowerObjectKind
  | PowerObject.actorObj _ => PowerObjectKind.actorKind
  | PowerObject.groupObj _ => PowerObjectKind.groupKind
  | PowerObject.institutionObj _ => PowerObjectKind.institutionKind
  | PowerObject.resourceObj _ => PowerObjectKind.resourceKind
  | PowerObject.ruleObj _ => PowerObjectKind.ruleKind
  | PowerObject.stateObj _ => PowerObjectKind.stateKind
  | PowerObject.outcomeObj _ => PowerObjectKind.outcomeKind

/-- Canonical objects on the one common path. -/
def farmerObj : PowerObject := PowerObject.actorObj farmer
def herdObj : PowerObject := PowerObject.resourceObj herd
def bankObj : PowerObject := PowerObject.institutionObj bank
def ruleObj1 : PowerObject := PowerObject.ruleObj ruleV1

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
objects have pairwise distinct kinds where the plan requires
separation, the herd claim stays grounded in the same farmer,
herd and event as Stages 1813-1820, and the bank's Stage 1845
authorization function is a property of the institution object,
not of the resource object. -/
theorem power_object_ontology1961_PARTIAL :
    objectKind farmerObj = PowerObjectKind.actorKind ∧
      objectKind herdObj = PowerObjectKind.resourceKind ∧
      objectKind bankObj = PowerObjectKind.institutionKind ∧
      objectKind ruleObj1 = PowerObjectKind.ruleKind ∧
      herdClaim.claimant = farmer ∧ herdClaim.asset = herd ∧
      Controls canonicalMatrix bank Power.authorization ∧
      registry ≠ bank := by
  exact ⟨rfl, rfl, rfl, rfl, canonical_claim_grounded.2.2.1,
    canonical_claim_grounded.2.1,
    witness_1845.2.1,
    canonical_institutions_distinct.1⟩

/-- Witness (Test A): applies the headline to the canonical path
and exhibits group, state and outcome objects as further distinct
kinds on the same path. -/
theorem witness_1961 :
    objectKind (PowerObject.groupObj [farmer]) =
        PowerObjectKind.groupKind ∧
      objectKind (PowerObject.stateObj 7) =
        PowerObjectKind.stateKind ∧
      objectKind (PowerObject.outcomeObj 3) =
        PowerObjectKind.outcomeKind ∧
      objectKind farmerObj ≠ objectKind herdObj ∧
      Controls canonicalMatrix bank Power.authorization :=
  ⟨rfl, rfl, rfl, by decide,
    power_object_ontology1961_PARTIAL.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped leg: kind separation). In the same
model, an actor object is not a resource object and a rule object
is not a state object even when numeric ids coincide: dropping
the kind tag would identify objects the plan keeps apart. -/
theorem kind_separation_drop_NEGATIVE :
    PowerObject.actorObj ⟨1⟩ ≠ PowerObject.resourceObj ⟨1⟩ ∧
      PowerObject.ruleObj ⟨1⟩ ≠ PowerObject.stateObj 1 ∧
      PowerObject.stateObj 1 ≠ PowerObject.outcomeObj 1 ∧
      objectKind (PowerObject.actorObj ⟨1⟩) ≠
        objectKind (PowerObject.resourceObj ⟨1⟩) := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> intro h <;> cases h

/-- Hollow audit (Test D): kind and identity are computed from
constructors and payloads, not supplied flags; changing the
payload changes the object, and no actor object equals any
institution object. -/
theorem power_object_not_supplied_hollow :
    (∀ a : Actor, ∀ i : Institution,
      PowerObject.actorObj a ≠ PowerObject.institutionObj i) ∧
      PowerObject.actorObj ⟨1⟩ ≠ PowerObject.actorObj ⟨2⟩ ∧
      objectKind farmerObj = PowerObjectKind.actorKind := by
  refine ⟨?_, by decide, rfl⟩
  intro a i h
  cases h

#print axioms PowerArchitecture.power_object_ontology1961_PARTIAL
#print axioms PowerArchitecture.kind_separation_drop_NEGATIVE
#print axioms PowerArchitecture.witness_1961

end PowerArchitecture
