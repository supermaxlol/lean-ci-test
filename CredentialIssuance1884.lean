/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IssuerAuthorityRegistry1883

/-!
# Credential issuance: credentials tied to issuer attestations (1884)

Plan objective (Wave I): model the issuance of credentials tied to
issuer attestations. Four questions stay separate, as the plan
requires: authenticity (the attestation's signature check passed --
here a supplied Boolean leg, no signature scheme is modelled or
claimed), authority (Stage 1883 registry), schema conformance
(Stage 1882) and truth (Stage 1819). A bank attestation over the
herd claim can be authentic and still not be a sound issuance,
because the bank has no ownership authority (plan negative: a valid
signature from an unauthorised issuer must not establish
eligibility). A registry attestation over the overstated claim can
be a sound issuance and still not be true.

Composition (exact): Stages 1881-1883 objects and headlines;
`valid_rejection_case` for the false-claim leg. Salvage: old
`batch1877-1884/Credential1881` (validity folded into one predicate
over Nat fields) and `batch1885-1892/*` audited, 0 keep as-is.

**Status: PARTIAL** (in-model legs proved; PROVED-CONDITIONAL on the
supplied signature-check leg and registry). No cryptographic
authenticity, key management or real issuer is established; that is
Wave II territory and remains OPEN here. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- An issuer attestation: this issuer asserted this claim under this
schema at this time, with a supplied signature-check outcome.
`signatureValid` is an input leg, not a proved cryptographic fact. -/
structure Attestation where
  id : Nat
  issuer : Institution
  claim : VerifiableClaim
  schema : CredentialSchema
  attestedAt : Time
  signatureValid : Bool
  deriving DecidableEq, Repr

/-- A credential: an issuer-attested claim held by a holder, tied to
its attestation by identifier, with issuance and expiry times.
Validity at a time is Stage 1886; trust for a purpose is 1887. -/
structure Credential where
  id : Nat
  issuer : Institution
  holder : Actor
  claim : VerifiableClaim
  schema : CredentialSchema
  attestationId : Nat
  issuedAt : Time
  expiresAt : Time
  deriving DecidableEq, Repr

/-- Authenticity leg only: the supplied signature check passed. Says
nothing about authority, provenance or truth. -/
def AuthenticAttestation (a : Attestation) : Prop :=
  a.signatureValid = true

/-- Sound issuance: credential and attestation agree on issuer,
claim and schema; the attestation is authentic; the issuer was
authorised for the schema's scope at issuance; the schema accepts
the claim; the validity interval is non-empty. Truth of the claim
is deliberately not a leg. -/
def IssuanceSound (reg : IssuerRegistry) (cred : Credential)
    (att : Attestation) : Prop :=
  att.issuer = cred.issuer ∧ att.claim = cred.claim ∧
    att.schema = cred.schema ∧ cred.attestationId = att.id ∧
    AuthenticAttestation att ∧
    AuthorisedIssuer reg cred.issuer cred.schema.requiredScope
      cred.issuedAt ∧
    SchemaAccepts cred.schema cred.claim ∧
    cred.issuedAt ≤ cred.expiresAt

/-- Canonical attestation: the registry attests the canonical herd
claim under the canonical schema at time 5. -/
def canonicalAttestation : Attestation :=
  ⟨1, registry, canonicalVerifiableClaim, canonicalSchema, 5, true⟩

/-- Canonical credential: held by the farmer, issued at 5, expires
at 50, tied to the canonical attestation. -/
def canonicalCredential : Credential :=
  ⟨1, registry, farmer, canonicalVerifiableClaim, canonicalSchema,
    1, 5, 50⟩

/-- Unauthorised-issuer variant: the bank attests the same claim,
signature check passing, and issues a credential over it. Authentic,
but the bank has no ownership authority. -/
def bankAttestation : Attestation :=
  { canonicalAttestation with id := 2, issuer := bank }

def bankCredential : Credential :=
  { canonicalCredential with id := 2, issuer := bank, attestationId := 2 }

/-- False-claim variant: the registry attests the overstated claim.
Authorised and authentic; the proposition is still false. -/
def overstatedAttestation : Attestation :=
  { canonicalAttestation with
    id := 3, claim := overstatedVerifiableClaim }

def overstatedCredential : Credential :=
  { canonicalCredential with
    id := 3, claim := overstatedVerifiableClaim, attestationId := 3 }

/-- Headline (PARTIAL as a stage, proved in-model): canonical
issuance is sound; the bank issuance is authentic but not sound
(authority leg); the overstated issuance is sound but its claim is
not true. Authenticity, authority and truth are three legs. -/
theorem credentialIssuance1884_PARTIAL :
    IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      AuthenticAttestation bankAttestation ∧
      ¬ IssuanceSound canonicalIssuerRegistry bankCredential
        bankAttestation ∧
      IssuanceSound canonicalIssuerRegistry overstatedCredential
        overstatedAttestation ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, by decide,
      credentialSchemaVersioning1882_PARTIAL.1, by decide⟩, rfl, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, by decide,
      ⟨rfl, credentialSchemaVersioning1882_PARTIAL.1.2⟩, by decide⟩,
    valid_rejection_case.2.1⟩
  intro h
  have hno : ¬ AuthorisedIssuer canonicalIssuerRegistry bank
      EvidenceScope.ownership 5 := by decide
  exact hno h.2.2.2.2.2.1

/-- Witness (Test A): sound issuance on the common path composed with
the gate outcome for the same claim and evidence: credential,
recognition and approval line up, financing still unauthorised. -/
theorem witness_1884 :
    IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      canonicalCredential.holder = farmer ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨credentialIssuance1884_PARTIAL.1, rfl, valid_recognition_case.2.2.1,
    recognition_not_financing.2⟩

/-- Issuance with the authority leg dropped: agreement, authenticity,
schema and interval only. -/
def IssuanceWithoutAuthority (cred : Credential)
    (att : Attestation) : Prop :=
  att.issuer = cred.issuer ∧ att.claim = cred.claim ∧
    att.schema = cred.schema ∧ cred.attestationId = att.id ∧
    AuthenticAttestation att ∧ SchemaAccepts cred.schema cred.claim ∧
    cred.issuedAt ≤ cred.expiresAt

/-- NEGATIVE (Test B, dropped hypothesis: issuer authority; plan
negative). Drop authority and the bank's authentic credential over
the herd claim passes every remaining leg. With authority, it is
not a sound issuance: a valid signature from an unauthorised issuer
establishes no eligibility. -/
theorem unauthorised_issuer_NEGATIVE :
    IssuanceWithoutAuthority bankCredential bankAttestation ∧
      AuthenticAttestation bankAttestation ∧
      ¬ IssuanceSound canonicalIssuerRegistry bankCredential
        bankAttestation ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.ownership 5 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl,
      credentialSchemaVersioning1882_PARTIAL.1, by decide⟩, rfl,
    credentialIssuance1884_PARTIAL.2.2.1, by decide⟩

/-- Hollow audit (Test D): two credentials identical in claim, schema,
holder and times, both authentically attested, differing only in
issuer; one issuance is sound and the other is not. Soundness is
not a credential field, and authenticity does not collapse into
authority. -/
theorem authenticity_not_authority_hollow :
    bankCredential.claim = canonicalCredential.claim ∧
      bankCredential.schema = canonicalCredential.schema ∧
      AuthenticAttestation bankAttestation ∧
      AuthenticAttestation canonicalAttestation ∧
      IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      ¬ IssuanceSound canonicalIssuerRegistry bankCredential
        bankAttestation :=
  ⟨rfl, rfl, rfl, rfl, credentialIssuance1884_PARTIAL.1,
    credentialIssuance1884_PARTIAL.2.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.credentialIssuance1884_PARTIAL
#print axioms InstitutionalAccessControl.witness_1884
#print axioms InstitutionalAccessControl.unauthorised_issuer_NEGATIVE
#print axioms InstitutionalAccessControl.authenticity_not_authority_hollow
