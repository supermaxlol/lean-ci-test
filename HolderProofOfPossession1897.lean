/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CredentialFoundationCapstone1888
import CryptographicAssumptionRegistry1896

/-!
# Holder proof of possession (Stage 1897, Wave III)

Plan (FULL_PLAN_1881_1960_RECOVERED.md, Wave III): prove control
of an issued credential without revealing unnecessary secrets.
This module also carries the wave's canonical credential model.
It now imports the Wave I capstone `CredentialFoundationCapstone1888`
and the Wave II capstone `CryptographicAssumptionRegistry1896`, and
the bridge section below joins `PrivateEligibility.Credential` to
Stage 1884 `InstitutionalAccessControl.Credential` by an explicit
bridge predicate, not by identification. Preserved: credential id,
issuer identity, holder identity and schema identifier. Lost on the
Wave III side: holder key and private attributes (no Wave I field);
lost on the Wave I side: the verifiable claim, schema
version/predicate/unit/scope, attestation identifier and
issuance/expiry times (no Wave III field). The wave's demonstration
credential `witnessCred` (id 7, issuer 3, holder 11, schema 2) does
not correspond to the Wave I canonical credential (id 1, registry,
farmer, schema 1); the bridge witness is the corresponding object
`bridgeCred1897`, and the NEGATIVE below proves the demonstration
object itself does not bridge. Phase A/B
overlap audit: Stage 1814 `EvidenceRecord`/`ProvenanceSound` and
Stage 1815 `Admissible` govern evidence provenance/admissibility,
Stage 1824 `project`/`allowedFields` and Stage 1827 `CanAccess`
govern institutional data projection/access, Stage 1825
`ThresholdCriteria` governs rule-versioned classification; none
defines a credential, holder secret or possession relation, so
nothing here duplicates them and the gate composition is owed to
Wave IV (1905-1912). Superseded index draft
`EligibilityVersion1897`: 0 keep as-is.

The tag arithmetic is an abstract stand-in for a signature/ZK
relation, not a cryptographic construction: every security
reading is conditional on a real scheme instantiating this
interface, registered in the Wave II assumption registry
(Stage 1896): the canonical registry is assumed/open and discharges
nothing, composed in the bridge witness below.

**Status: PARTIAL (conditional crypto).** Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- Credential attribute kinds. `govId`, `address` and
`birthDate` are the attributes the Wave III demonstration must
never need to reveal. -/
inductive Attr where
  | age
  | income
  | balance
  | asset
  | qualification
  | govId
  | address
  | birthDate
  deriving DecidableEq, Repr

/-- Canonical credential for Wave III: issuer, holder, schema,
the holder's public key, and private attributes. The holder
secret itself is never a credential field. -/
structure Credential where
  id : Nat
  issuer : Nat
  holder : Nat
  schema : Nat
  holderKey : Nat
  attrs : List (Attr × Nat)
  deriving DecidableEq, Repr

/-- Look up a private attribute value; absent attributes read 0. -/
def lookupAttr : List (Attr × Nat) → Attr → Nat
  | [], _ => 0
  | (a, v) :: rest, target =>
      if a = target then v else lookupAttr rest target

/-- Abstract tag modulus. Collisions modulo this number are what
make the verifier view non-determining in the privacy tests. -/
def tagModulus : Nat := 1000003

/-- Public key derived from a holder secret (abstract relation). -/
def publicKeyOf (secret : Nat) : Nat := (secret * 31) % tagModulus

/-- A possession proof: credential id, challenge nonce and a
response tag. It has no field that could carry the secret or any
attribute. -/
structure PossessionProof where
  credId : Nat
  nonce : Nat
  responseTag : Nat
  deriving DecidableEq, Repr

/-- Honest prover: answer the nonce challenge from the secret. -/
def makePossession (cred : Credential) (secret nonce : Nat) :
    PossessionProof where
  credId := cred.id
  nonce := nonce
  responseTag := (secret * 31 + nonce) % tagModulus

/-- Verifier check against the credential's public holder key and
the current challenge nonce. -/
def verifyPossession (cred : Credential) (nonce : Nat)
    (proof : PossessionProof) : Bool :=
  proof.credId == cred.id && proof.nonce == nonce &&
    proof.responseTag == (cred.holderKey + nonce) % tagModulus

/-- Completeness in-model: the honest holder, whose secret
matches the credential's public key, is always accepted. -/
theorem possession_completeness (cred : Credential)
    (secret nonce : Nat)
    (hkey : cred.holderKey = publicKeyOf secret) :
    verifyPossession cred nonce (makePossession cred secret nonce)
      = true := by
  unfold verifyPossession makePossession publicKeyOf tagModulus at *
  simp [hkey, Nat.add_mod, Nat.mul_mod]

/-- Canonical witness credential: age 20, with government id,
address and birth date present as private attributes. -/
def witnessCred : Credential where
  id := 7
  issuer := 3
  holder := 11
  schema := 2
  holderKey := publicKeyOf 42
  attrs := [(Attr.age, 20), (Attr.income, 5000),
    (Attr.govId, 999111), (Attr.address, 555222),
    (Attr.birthDate, 20050101)]

theorem witness_1897 :
    verifyPossession witnessCred 12345
      (makePossession witnessCred 42 12345) = true := by
  decide

/-- NEGATIVE: drop the matching-secret hypothesis and possession
fails; a stolen credential copy without the secret, a proof for
a stale nonce, and a proof naming another credential are all
rejected. -/
theorem possession_drop_NEGATIVE :
    verifyPossession witnessCred 12345
        (makePossession witnessCred 43 12345) = false ∧
      verifyPossession witnessCred 999
        (makePossession witnessCred 42 12345) = false ∧
      verifyPossession witnessCred 12345
        (makePossession { witnessCred with id := 8 } 42 12345)
        = false := by
  decide

/-- Privacy test: the verifier view does not determine the
secret. Two different secrets, a modulus apart, produce the
identical public key and identical proof, so acceptance cannot
reveal which secret the holder used, let alone its value beyond
the abstract tag. A real scheme must discharge this properly;
here it is conditional on the tag interface. -/
theorem possession_privacy_view_not_determining :
    publicKeyOf 42 = publicKeyOf (42 + tagModulus) ∧
      makePossession witnessCred 42 12345
        = makePossession witnessCred (42 + tagModulus) 12345 ∧
      42 ≠ 42 + tagModulus := by
  decide

/-- Hollow audit: acceptance is not a supplied field. The same
credential and nonce accept or reject depending only on the
secret actually used, and the proof object cannot state its own
validity. -/
theorem possession_not_supplied_hollow :
    verifyPossession witnessCred 12345
        (makePossession witnessCred 42 12345) = true ∧
      verifyPossession witnessCred 12345
        (makePossession witnessCred 41 12345) = false := by
  decide

/-- Headline, PARTIAL conditional crypto: completeness for the
matching secret, rejection without it, and a verifier view that
does not determine the secret. -/
theorem holderProofOfPossession1897_PARTIAL :
    (∀ cred secret nonce, cred.holderKey = publicKeyOf secret →
      verifyPossession cred nonce
        (makePossession cred secret nonce) = true) ∧
    verifyPossession witnessCred 12345
      (makePossession witnessCred 43 12345) = false ∧
    makePossession witnessCred 42 12345
      = makePossession witnessCred (42 + tagModulus) 12345 :=
  ⟨possession_completeness, possession_drop_NEGATIVE.1,
    possession_privacy_view_not_determining.2.1⟩


/-! ## Wave III to Wave I/II bridge (Stage 1897 rewiring)

Bridge, not identification, between the two `Credential` types.
Preserved: id, issuer identity, holder identity, schema identifier.
Lost: holder key and private attributes exist only on the Wave III
side; claim, schema version/predicate/unit/scope, attestation id and
issuance/expiry times exist only on the Wave I side. -/

def CredentialBridge1897 (c : Credential)
    (d : InstitutionalAccessControl.Credential) : Prop :=
  c.id = d.id ∧ c.issuer = d.issuer.id ∧ c.holder = d.holder.id ∧
    c.schema = d.schema.id

/-- The Wave III credential corresponding to the Wave I canonical
credential: id 1, issuer registry (id 1), holder farmer (id 1),
schema 1, with the demonstration attributes and holder key carried
only on this side of the bridge. -/
def bridgeCred1897 : Credential where
  id := 1
  issuer := 1
  holder := 1
  schema := 1
  holderKey := publicKeyOf 42
  attrs := witnessCred.attrs

/-- Bridge theorem: a bridged credential whose holder key matches
the holder secret passes possession (Stage 1897 completeness applied)
and is the same credential, issuer, holder and schema as its Wave I
counterpart. Possession is proved on this side; identity
correspondence is the bridge legs. -/
theorem credential_bridge_1897 (c : Credential)
    (d : InstitutionalAccessControl.Credential) (secret nonce : Nat)
    (h : CredentialBridge1897 c d)
    (hkey : c.holderKey = publicKeyOf secret) :
    verifyPossession c nonce (makePossession c secret nonce) = true ∧
      c.id = d.id ∧ c.issuer = d.issuer.id ∧
      c.holder = d.holder.id ∧ c.schema = d.schema.id :=
  ⟨possession_completeness c secret nonce hkey,
    h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Witness (Test A) applying the bridge, composed with
`credentialFoundationCapstone1888_PARTIAL` and
`cryptographicAssumptionRegistry1896_PARTIAL`: `bridgeCred1897`
bridges to the Wave I canonical credential, possession verifies for
secret 42, that canonical credential was soundly issued and is
current at time 10 and accepted for lending, and the Wave II
assumption registry for the tag interface is valid but discharges
nothing (assumed/open entries, total registered error 1/50). -/
theorem witness_1897_waveI_bridge :
    CredentialBridge1897 bridgeCred1897
        InstitutionalAccessControl.canonicalCredential ∧
      verifyPossession bridgeCred1897 12345
        (makePossession bridgeCred1897 42 12345) = true ∧
      InstitutionalAccessControl.IssuanceSound
        InstitutionalAccessControl.canonicalIssuerRegistry
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalAttestation ∧
      InstitutionalAccessControl.CredentialValidAt
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalValidityWindow 10 ∧
      InstitutionalAccessControl.AcceptedForUse
        InstitutionalAccessControl.canonicalTrustPolicy
        InstitutionalAccessControl.canonicalIssuerRegistry
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalAttestation
        InstitutionalAccessControl.canonicalValidityWindow 10
        InstitutionalAccessControl.Purpose.lending
        InstitutionalAccessControl.ruleV1 ∧
      InstitutionalAccessControl.ValidRegistry
        InstitutionalAccessControl.canonicalRegistry ∧
      ¬ InstitutionalAccessControl.RegistryDischarged
        InstitutionalAccessControl.canonicalRegistry ∧
      InstitutionalAccessControl.totalRegisteredError
        InstitutionalAccessControl.canonicalRegistry = 1 / 50 := by
  obtain ⟨-, -, -, -, -, hsound, -, -, hvalid, haccept, -, -, -⟩ :=
    InstitutionalAccessControl.credentialFoundationCapstone1888_PARTIAL
  obtain ⟨hreg, htotal, hnodischarge, -⟩ :=
    InstitutionalAccessControl.cryptographicAssumptionRegistry1896_PARTIAL
  exact ⟨⟨rfl, rfl, rfl, rfl⟩,
    (credential_bridge_1897 bridgeCred1897
      InstitutionalAccessControl.canonicalCredential 42 12345
      ⟨rfl, rfl, rfl, rfl⟩ rfl).1,
    hsound, hvalid, haccept, hreg, hnodischarge, htotal⟩

/-- NEGATIVE (Test B, dropped hypothesis: the correspondence legs).
Possession alone does not bridge: the demonstration credential
verifies possession for its secret, yet it does not bridge to the
Wave I canonical credential, because its id, issuer, holder and
schema numerals are different objects. Same model, correspondence
dropped. -/
theorem credential_bridge_drop_NEGATIVE :
    verifyPossession witnessCred 12345
        (makePossession witnessCred 42 12345) = true ∧
      ¬ CredentialBridge1897 witnessCred
        InstitutionalAccessControl.canonicalCredential := by
  refine ⟨witness_1897, ?_⟩
  intro h
  exact (by decide : ¬ (7 : Nat) = 1) h.1

/-- Hollow audit (Test D): the bridge is not a supplied field and
does not determine the lost legs. Changing only the private
attributes keeps the bridge while changing the recorded age;
changing only the id breaks it. Attribute content is therefore not
carried by the bridge conclusion, and identity correspondence is
operative, not decoration. -/
theorem credential_bridge_not_supplied_hollow :
    CredentialBridge1897 bridgeCred1897
        InstitutionalAccessControl.canonicalCredential ∧
      CredentialBridge1897
        { bridgeCred1897 with attrs := [(Attr.age, 17)] }
        InstitutionalAccessControl.canonicalCredential ∧
      lookupAttr bridgeCred1897.attrs Attr.age ≠ 17 ∧
      ¬ CredentialBridge1897 { bridgeCred1897 with id := 8 }
        InstitutionalAccessControl.canonicalCredential := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide, ?_⟩
  intro h
  exact (by decide : ¬ (8 : Nat) = 1) h.1

#print axioms PrivateEligibility.credential_bridge_1897
#print axioms PrivateEligibility.witness_1897_waveI_bridge
#print axioms PrivateEligibility.credential_bridge_drop_NEGATIVE
#print axioms PrivateEligibility.credential_bridge_not_supplied_hollow
#print axioms PrivateEligibility.holderProofOfPossession1897_PARTIAL
#print axioms PrivateEligibility.possession_drop_NEGATIVE
#print axioms PrivateEligibility.witness_1897

end PrivateEligibility
