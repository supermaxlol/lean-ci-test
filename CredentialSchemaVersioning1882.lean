/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import VerifiableClaimSemantics1881

/-!
# Credential schema versioning: types, units, schemas, versions (1882)

Plan objective (Wave I): give claims stable types, units, schemas and
version identifiers. A schema pins which predicate it governs, the
value type and unit a quantity must carry, the evidence scope it
belongs to (Stage 1814 `EvidenceScope`, reused, not duplicated) and
a version identifier. Version pinning is exact: a version-2 schema
may accept the same claim, but it does not satisfy a version-1 pin,
exactly as Stage 1815 admissibility is relative to a rulebook
version. A schema with the right predicate and the wrong unit does
not accept the claim: twelve years is not twelve head.

Composition (exact): Stage 1881 canonical/overstated claims; Stage
1815 `admissibility_rule_dependent` and `rulebookV1`/`rulebookV2`
version discipline composed in the witness. Salvage: old
`batch1877-1884/Credential1881` schema-as-Nat field audited, 0 keep
as-is; a bare Nat cannot express type/unit/scope.

**Status: PARTIAL** (in-model legs proved; PROVED-CONDITIONAL on the
supplied schemas). Which schemas a real issuer adopts, and schema
migration legitimacy, are OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- Stable value types a credential claim quantity can carry. -/
inductive ClaimValueType where
  | count
  | boolean
  | date
  | identifier
  deriving DecidableEq, Repr

/-- Units a claim quantity can be measured in. Unit is part of the
meaning: the same numeral in a different unit is a different claim. -/
inductive ClaimUnit where
  | head
  | years
  | currencyUnits
  | unitless
  deriving DecidableEq, Repr

/-- A credential schema: stable identifier and version, the predicate
governed, value type, unit, and the Stage 1814 evidence scope the
credential belongs to. -/
structure CredentialSchema where
  id : Nat
  version : Nat
  predicate : ClaimPredicate
  valueType : ClaimValueType
  unit : ClaimUnit
  requiredScope : EvidenceScope
  deriving DecidableEq, Repr

/-- Canonical schema, version 1: ownership quantity as a count of
head, ownership evidence scope. -/
def canonicalSchema : CredentialSchema :=
  ⟨1, 1, ClaimPredicate.ownsQuantity, ClaimValueType.count,
    ClaimUnit.head, EvidenceScope.ownership⟩

/-- Version 2 of the same schema: same type/unit/scope, new version
identifier. Acceptance may carry over; a version pin does not. -/
def canonicalSchemaV2 : CredentialSchema :=
  { canonicalSchema with version := 2 }

/-- Wrong-unit variant: ownership quantity measured in years. Same
predicate, same version number, different meaning. -/
def wrongUnitSchema : CredentialSchema :=
  { canonicalSchema with unit := ClaimUnit.years }

/-- Well-typed schema: an ownership-quantity schema must type its
quantity as a count of head. Named leg, so dropping it is the
NEGATIVE below. -/
def WellTypedSchema (s : CredentialSchema) : Prop :=
  s.predicate = ClaimPredicate.ownsQuantity →
    s.valueType = ClaimValueType.count ∧ s.unit = ClaimUnit.head

/-- A schema accepts a claim when the predicate matches and the
schema is well-typed. Acceptance is about form, not truth: the
overstated claim is accepted by the canonical schema and is false. -/
def SchemaAccepts (s : CredentialSchema) (c : VerifiableClaim) : Prop :=
  s.predicate = c.predicate ∧ WellTypedSchema s

/-- Exact version pin: the schema is the pinned version, not merely a
later compatible one. -/
def VersionPinned (s : CredentialSchema) (v : Nat) : Prop :=
  s.version = v

instance (s : CredentialSchema) (v : Nat) :
    Decidable (VersionPinned s v) :=
  inferInstanceAs (Decidable (s.version = v))

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
schema accepts the canonical claim and is pinned at version 1; the
version-2 schema accepts the same claim but fails the version-1 pin;
the wrong-unit schema does not accept it at all. -/
theorem credentialSchemaVersioning1882_PARTIAL :
    SchemaAccepts canonicalSchema canonicalVerifiableClaim ∧
      VersionPinned canonicalSchema 1 ∧
      SchemaAccepts canonicalSchemaV2 canonicalVerifiableClaim ∧
      ¬ VersionPinned canonicalSchemaV2 1 ∧
      ¬ SchemaAccepts wrongUnitSchema canonicalVerifiableClaim := by
  refine ⟨⟨rfl, ?_⟩, rfl, ⟨rfl, ?_⟩, by decide, ?_⟩
  · intro _
    exact ⟨rfl, rfl⟩
  · intro _
    exact ⟨rfl, rfl⟩
  · intro h
    exact absurd (h.2 rfl).2 (by decide)

/-- Witness (Test A): schema acceptance on the common path, composed
with Stage 1815 rule-version dependence: the same canonical evidence
is admissible under rulebook V1 and not under V2, so version
discipline in schemas and in rulebooks is one discipline. -/
theorem witness_1882 :
    SchemaAccepts canonicalSchema canonicalVerifiableClaim ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 ∧
      canonicalSchema.requiredScope = rulebookV1.requiredScope :=
  ⟨credentialSchemaVersioning1882_PARTIAL.1,
    admissibility_rule_dependent.1, admissibility_rule_dependent.2.1,
    rfl⟩

/-- Predicate-only acceptance: the schema leg with type/unit dropped. -/
def PredicateOnlyAccepts (s : CredentialSchema)
    (c : VerifiableClaim) : Prop :=
  s.predicate = c.predicate

/-- NEGATIVE (Test B, dropped hypothesis: type/unit well-typedness).
Drop the unit leg and the wrong-unit schema accepts the herd claim:
twelve would be read as years. Full schema acceptance rejects it,
and schema acceptance of the overstated claim still does not make
twenty head true. -/
theorem unit_leg_drop_NEGATIVE :
    PredicateOnlyAccepts wrongUnitSchema canonicalVerifiableClaim ∧
      ¬ SchemaAccepts wrongUnitSchema canonicalVerifiableClaim ∧
      SchemaAccepts canonicalSchema overstatedVerifiableClaim ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  ⟨rfl, credentialSchemaVersioning1882_PARTIAL.2.2.2.2,
    ⟨rfl, credentialSchemaVersioning1882_PARTIAL.1.2⟩,
    valid_rejection_case.2.1⟩

/-- Hollow audit (Test D): one claim, three schemas, three outcomes
(accept-and-pinned, accept-not-pinned, reject). Acceptance is a
relation between claim and schema, not a field of either alone; the
wrong-unit schema even shares the canonical version number. -/
theorem schema_acceptance_not_a_field_hollow :
    SchemaAccepts canonicalSchema canonicalVerifiableClaim ∧
      ¬ SchemaAccepts wrongUnitSchema canonicalVerifiableClaim ∧
      wrongUnitSchema.version = canonicalSchema.version ∧
      canonicalSchemaV2.id = canonicalSchema.id ∧
      ¬ VersionPinned canonicalSchemaV2 canonicalSchema.version :=
  ⟨credentialSchemaVersioning1882_PARTIAL.1,
    credentialSchemaVersioning1882_PARTIAL.2.2.2.2, rfl, rfl,
    credentialSchemaVersioning1882_PARTIAL.2.2.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.credentialSchemaVersioning1882_PARTIAL
#print axioms InstitutionalAccessControl.witness_1882
#print axioms InstitutionalAccessControl.unit_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.schema_acceptance_not_a_field_hollow
