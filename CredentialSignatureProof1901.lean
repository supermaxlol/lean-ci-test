/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RangeAndThresholdProof1900

/-!
# Credential signature proof (Stage 1901, Wave III)

Plan: verify issuer authenticity within the proof relation. The
relation checks three legs together: the registry entry names
the credential's issuer, the entry's authority scope covers the
attribute kind being proved, and the signature tag matches the
issuer key over the credential identity and schema. Wave I
negatives are preserved here: a valid tag from an unauthorised
issuer, or authority over one claim kind used for another, must
not establish eligibility. Authenticity is not truth: a properly
signed credential whose age attribute fails the predicate still
fails eligibility, and nothing here shows the issuer's original
observation was accurate.

Overlap audit (exact): Phase A Stage 1814
`EvidenceProvenance1814.ProvenanceSound`/`verified_intact_not_truth`
and Stage 1815 `Admissible` govern evidence records, not issuer
signature relations over credentials; the not-truth distinction
is composed in spirit and restated for credentials, not
duplicated as a theorem. The bridge section below joins this
registry entry to Stage 1883 `InstitutionalAccessControl.IssuerEntry`
and the Stage 1887 trust policy (both reached through the Stage 1897
imports of the Wave I/II capstones). Preserved: issuer identity and,
for asset/income/balance only, the authority scope; age,
qualification, government id, address and birth date have no Wave I
evidence-scope counterpart and are unmapped, not silently converted.
Lost: the Wave III verification key (no Wave I field), and the Wave I
authority window, delegation and multi-scope list (no Wave III
field). The demonstration entry (issuer 3, scope age) does not
bridge; the bridge witness is `bridgeIssuerEntry1901`. No superseded
index draft exists for
1901 (batch1901-1908 held oleans only): 0 keep as-is.

**Status: PARTIAL (conditional crypto).** Tag arithmetic is an
abstract interface, not a signature scheme. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- One issuer registry entry: identity, verification key, and
the single attribute kind this entry authorises. Delegation and
multi-scope authority are Wave I objects, bridged below. -/
structure IssuerEntry where
  issuer : Nat
  key : Nat
  scope : Attr
  deriving DecidableEq, Repr

/-- Abstract signature tag over credential identity and schema.
Deliberately independent of attribute values, so the signature
leg of a presentation need not expose them. -/
def signatureTag (key : Nat) (cred : Credential) : Nat :=
  (key * 131 + cred.id * 17 + cred.schema * 7 + cred.issuer)
    % tagModulus

/-- The in-relation authenticity check: right issuer, authorised
scope for the attribute being proved, matching tag. -/
def verifySignature (entry : IssuerEntry) (cred : Credential)
    (attr : Attr) (tag : Nat) : Bool :=
  entry.issuer == cred.issuer && entry.scope == attr &&
    tag == signatureTag entry.key cred

/-- Verifier view of the signature leg: issuer, schema, scope
and Boolean. No attribute value, no holder secret. -/
structure SignatureProofView where
  issuer : Nat
  schema : Nat
  scope : Attr
  result : Bool
  deriving DecidableEq, Repr

def signatureView (entry : IssuerEntry) (cred : Credential)
    (attr : Attr) (tag : Nat) : SignatureProofView where
  issuer := cred.issuer
  schema := cred.schema
  scope := attr
  result := verifySignature entry cred attr tag

/-- Canonical authorised issuer for age claims over the witness
credential. -/
def witnessIssuerEntry : IssuerEntry where
  issuer := 3
  key := 9001
  scope := Attr.age

theorem witness_1901 :
    verifySignature witnessIssuerEntry witnessCred Attr.age
      (signatureTag witnessIssuerEntry.key witnessCred) = true := by
  decide

/-- NEGATIVE, Wave I authority failures inside the relation: an
entry for another issuer with a self-consistent tag, authority
over age used to prove income, and a forged tag under the right
entry are all rejected. -/
theorem signature_authority_drop_NEGATIVE :
    verifySignature { witnessIssuerEntry with issuer := 4 }
        witnessCred Attr.age
        (signatureTag witnessIssuerEntry.key witnessCred)
      = false ∧
    verifySignature witnessIssuerEntry witnessCred Attr.income
        (signatureTag witnessIssuerEntry.key witnessCred)
      = false ∧
    verifySignature witnessIssuerEntry witnessCred Attr.age
        (signatureTag witnessIssuerEntry.key witnessCred + 1)
      = false := by
  decide

/-- Authenticity is not truth, and not eligibility: a correctly
signed credential recording age 17 verifies as authentic while
the age predicate over it fails. The signature attests who
issued the claim, not that the claim is true or sufficient. -/
theorem signature_authentic_not_eligible :
    verifySignature witnessIssuerEntry
        { witnessCred with attrs := [(Attr.age, 17)] } Attr.age
        (signatureTag witnessIssuerEntry.key
          { witnessCred with attrs := [(Attr.age, 17)] })
      = true ∧
    (predicateView { witnessCred with attrs := [(Attr.age, 17)] }
      ⟨Attr.age, 18⟩).result = false := by
  decide

/-- Privacy test: credentials with the same identity and schema
but different private attributes and holder produce the
identical signature view, so this leg exposes no attribute. -/
theorem signature_privacy_view_not_determining :
    signatureView witnessIssuerEntry witnessCred Attr.age
        (signatureTag witnessIssuerEntry.key witnessCred)
      = signatureView witnessIssuerEntry
          { { witnessCred with holder := 99 } with
              attrs := [(Attr.age, 44), (Attr.govId, 111999),
                (Attr.address, 222555),
                (Attr.birthDate, 19800101)] }
          Attr.age
          (signatureTag witnessIssuerEntry.key
            { { witnessCred with holder := 99 } with
                attrs := [(Attr.age, 44), (Attr.govId, 111999),
                  (Attr.address, 222555),
                  (Attr.birthDate, 19800101)] }) ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 44 := by
  decide

/-- Hollow audit: acceptance is computed from entry, credential,
scope and tag together; changing only the scope flips it. -/
theorem signature_not_supplied_hollow :
    verifySignature witnessIssuerEntry witnessCred Attr.age
        (signatureTag witnessIssuerEntry.key witnessCred) = true ∧
      verifySignature witnessIssuerEntry witnessCred
        Attr.qualification
        (signatureTag witnessIssuerEntry.key witnessCred)
      = false := by
  decide

/-- Headline, PARTIAL conditional crypto: issuer authenticity
verified inside the relation with scope enforced, authority
failures rejected, authenticity kept distinct from truth and
from eligibility. -/
theorem credentialSignatureProof1901_PARTIAL :
    verifySignature witnessIssuerEntry witnessCred Attr.age
        (signatureTag witnessIssuerEntry.key witnessCred) = true ∧
    verifySignature witnessIssuerEntry witnessCred Attr.income
        (signatureTag witnessIssuerEntry.key witnessCred)
      = false ∧
    (predicateView { witnessCred with attrs := [(Attr.age, 17)] }
      ⟨Attr.age, 18⟩).result = false :=
  ⟨witness_1901, signature_authority_drop_NEGATIVE.2.1,
    signature_authentic_not_eligible.2⟩


/-! ## Wave III to Wave I bridge (Stage 1901 rewiring)

Bridge, not identification, between the two `IssuerEntry` types.
Preserved: issuer identity and mapped authority scope. Lost: the
Wave III key; the Wave I authority window, delegation and remaining
scopes. Attribute kinds with no Wave I evidence scope (age,
qualification, govId, address, birthDate) map to `none`: authority
over them is not established by this bridge. -/

def scopeEvidence1901 : Attr → Option
    InstitutionalAccessControl.EvidenceScope
  | Attr.asset => some InstitutionalAccessControl.EvidenceScope.ownership
  | Attr.income =>
      some InstitutionalAccessControl.EvidenceScope.financingCapacity
  | Attr.balance =>
      some InstitutionalAccessControl.EvidenceScope.financingCapacity
  | _ => none

def IssuerEntryBridge1901 (e : IssuerEntry)
    (d : InstitutionalAccessControl.IssuerEntry) : Prop :=
  e.issuer = d.issuer.id ∧
    ∃ scope, scopeEvidence1901 e.scope = some scope ∧
      scope ∈ d.scopes

/-- The Wave III entry corresponding to the canonical registry's
ownership entry: issuer registry (id 1), scope asset, which maps to
the ownership evidence scope. -/
def bridgeIssuerEntry1901 : IssuerEntry where
  issuer := 1
  key := 9001
  scope := Attr.asset

/-- The canonical registry's ownership entry on the Wave I side. -/
def canonicalRegistryEntry1901 :
    InstitutionalAccessControl.IssuerEntry :=
  ⟨InstitutionalAccessControl.registry,
    [InstitutionalAccessControl.EvidenceScope.ownership], 0, 100, none⟩

/-- Bridge theorem: a bridged entry that is in a Wave I registry,
inside its authority window, makes its issuer an authorised issuer
for the mapped scope at that time (Stage 1883 `AuthorisedIssuer`
constructed from the bridge legs, not restated). -/
theorem issuer_entry_bridge_1901 (e : IssuerEntry)
    (d : InstitutionalAccessControl.IssuerEntry)
    (reg : InstitutionalAccessControl.IssuerRegistry)
    (t : InstitutionalAccessControl.Time)
    (h : IssuerEntryBridge1901 e d) (hmem : d ∈ reg.entries)
    (hfrom : d.validFrom ≤ t) (huntil : t ≤ d.validUntil) :
    ∃ scope, scopeEvidence1901 e.scope = some scope ∧
      InstitutionalAccessControl.AuthorisedIssuer reg
        ⟨e.issuer⟩ scope t := by
  obtain ⟨hissuer, scope, hscope, hinscopes⟩ := h
  refine ⟨scope, hscope, d, hmem, ?_, hinscopes, hfrom, huntil⟩
  cases hd : d.issuer with
  | mk i =>
    simp [hd] at hissuer ⊢
    exact hissuer.symm

/-- Witness (Test A) applying the bridge, composed with the Wave I
capstone and Stage 1887 trust policy: the bridge entry bridges to
the canonical registry entry, its signature leg verifies over the
bridged credential for the asset scope, the registry is an authorised
ownership issuer at time 10, is trusted for lending under the
canonical trust policy, and the canonical credential is accepted for
lending. Authority, trust and signature are separate legs. -/
theorem witness_1901_waveI_bridge :
    IssuerEntryBridge1901 bridgeIssuerEntry1901
        canonicalRegistryEntry1901 ∧
      verifySignature bridgeIssuerEntry1901 bridgeCred1897 Attr.asset
        (signatureTag bridgeIssuerEntry1901.key bridgeCred1897)
        = true ∧
      InstitutionalAccessControl.AuthorisedIssuer
        InstitutionalAccessControl.canonicalIssuerRegistry
        InstitutionalAccessControl.registry
        InstitutionalAccessControl.EvidenceScope.ownership 10 ∧
      InstitutionalAccessControl.TrustedIssuer
        InstitutionalAccessControl.canonicalTrustPolicy
        InstitutionalAccessControl.registry
        InstitutionalAccessControl.EvidenceScope.ownership
        InstitutionalAccessControl.Purpose.lending ∧
      InstitutionalAccessControl.AcceptedForUse
        InstitutionalAccessControl.canonicalTrustPolicy
        InstitutionalAccessControl.canonicalIssuerRegistry
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalAttestation
        InstitutionalAccessControl.canonicalValidityWindow 10
        InstitutionalAccessControl.Purpose.lending
        InstitutionalAccessControl.ruleV1 := by
  obtain ⟨-, -, -, hauth, -, -, -, -, -, haccept, -, -, -⟩ :=
    InstitutionalAccessControl.credentialFoundationCapstone1888_PARTIAL
  refine ⟨⟨rfl, InstitutionalAccessControl.EvidenceScope.ownership,
      rfl, by decide⟩, by decide, hauth, by decide, haccept⟩

/-- NEGATIVE (Test B, dropped hypotheses: issuer correspondence and
scope mapping). A verifying signature leg alone does not bridge: the
demonstration entry verifies for age, yet it does not bridge to the
canonical registry entry, because age has no Wave I evidence-scope
counterpart (and its issuer numeral is not the registry). Same
model, mapping dropped. -/
theorem issuer_entry_bridge_drop_NEGATIVE :
    verifySignature witnessIssuerEntry witnessCred Attr.age
        (signatureTag witnessIssuerEntry.key witnessCred) = true ∧
      scopeEvidence1901 Attr.age = none ∧
      ¬ IssuerEntryBridge1901 witnessIssuerEntry
        canonicalRegistryEntry1901 := by
  refine ⟨witness_1901, rfl, ?_⟩
  intro h
  obtain ⟨-, scope, hscope, -⟩ := h
  have hnone : scopeEvidence1901 witnessIssuerEntry.scope = none := rfl
  rw [hnone] at hscope
  cases hscope

/-- Hollow audit (Test D): the bridge conclusion is not a supplied
field and does not carry the lost key leg. Changing only the key
keeps the bridge while breaking the signature leg; changing only the
scope to age breaks the bridge. Key and scope are operative on
different sides of the bridge. -/
theorem issuer_entry_bridge_not_supplied_hollow :
    IssuerEntryBridge1901 { bridgeIssuerEntry1901 with key := 1 }
        canonicalRegistryEntry1901 ∧
      verifySignature { bridgeIssuerEntry1901 with key := 1 }
          bridgeCred1897 Attr.asset
          (signatureTag bridgeIssuerEntry1901.key bridgeCred1897)
        = false ∧
      ¬ IssuerEntryBridge1901
        { bridgeIssuerEntry1901 with scope := Attr.age }
        canonicalRegistryEntry1901 := by
  refine ⟨⟨rfl, InstitutionalAccessControl.EvidenceScope.ownership,
      rfl, by decide⟩, by decide, ?_⟩
  intro h
  obtain ⟨-, scope, hscope, -⟩ := h
  simp [scopeEvidence1901] at hscope

#print axioms PrivateEligibility.issuer_entry_bridge_1901
#print axioms PrivateEligibility.witness_1901_waveI_bridge
#print axioms PrivateEligibility.issuer_entry_bridge_drop_NEGATIVE
#print axioms PrivateEligibility.issuer_entry_bridge_not_supplied_hollow
#print axioms PrivateEligibility.credentialSignatureProof1901_PARTIAL
#print axioms PrivateEligibility.signature_authority_drop_NEGATIVE
#print axioms PrivateEligibility.witness_1901

end PrivateEligibility
