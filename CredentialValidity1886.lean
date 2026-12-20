/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ClaimProvenanceBinding1885

/-!
# Credential validity: issuance, expiry, suspension, periods (1886)

Plan objective (Wave I): define issuance, expiry, suspension and
validity periods. Validity is a relation between a credential, its
validity window and a time: before issuance it is not yet valid,
after expiry it is not current (plan negative: an expired credential
must not be accepted as current), and from suspension it is not
valid even inside its window. An authentic, authorised, soundly
issued credential still expires: validity is a separate leg from
authenticity, authority, provenance and truth.

Composition (exact): Stages 1884-1885 canonical credential, issuance
and provenance headlines; Stage 1815 `window_leg_NEGATIVE` composed
as the evidence-window analogue, not identified with credential
validity. Salvage: old `batch1885-1892/CredentialRevocation1885`
audited, 0 keep as-is; its revocation registry is Wave III status
material (Stage 1903), and suspension here is a validity leg, not a
privacy-preserving status mechanism.

**Status: PARTIAL** (in-model legs proved; PROVED-CONDITIONAL on the
supplied window). Who may suspend, notice, reinstatement and status
checking without tracking are OPEN (Stages 1903, 1913-1920).
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- A validity window: issuance and expiry times, and a suspension
time if suspended. Kept separate from the credential so suspension
is a status change, not a re-issuance. -/
structure ValidityWindow where
  issuedAt : Time
  expiresAt : Time
  suspendedFrom : Option Time
  deriving DecidableEq, Repr

/-- Canonical window: issued at 5, expires at 50, not suspended.
Matches the canonical credential's own times. -/
def canonicalValidityWindow : ValidityWindow := ⟨5, 50, none⟩

/-- Suspended variant: same window, suspended from time 20. -/
def suspendedValidityWindow : ValidityWindow := ⟨5, 50, some 20⟩

/-- Credential valid at a time: window matches the credential's
issuance/expiry, the time lies in the window, and suspension has
not yet taken effect. All legs named. -/
def CredentialValidAt (cred : Credential) (w : ValidityWindow)
    (t : Time) : Prop :=
  w.issuedAt = cred.issuedAt ∧ w.expiresAt = cred.expiresAt ∧
    w.issuedAt ≤ t ∧ t ≤ w.expiresAt ∧
    (∀ s : Time, w.suspendedFrom = some s → t < s)


/-- Headline (PARTIAL as a stage, proved in-model): the canonical
credential is valid at time 10, not valid before issuance, not
valid after expiry, and under suspension valid at 10 but not at 20
or 30. -/
theorem credentialValidity1886_PARTIAL :
    CredentialValidAt canonicalCredential canonicalValidityWindow 10 ∧
      ¬ CredentialValidAt canonicalCredential canonicalValidityWindow 4 ∧
      ¬ CredentialValidAt canonicalCredential canonicalValidityWindow 51 ∧
      CredentialValidAt canonicalCredential suspendedValidityWindow 10 ∧
      ¬ CredentialValidAt canonicalCredential suspendedValidityWindow 20 ∧
      ¬ CredentialValidAt canonicalCredential suspendedValidityWindow 30 := by
  refine ⟨⟨rfl, rfl, by decide, by decide, ?_⟩, ?_, ?_,
    ⟨rfl, rfl, by decide, by decide, ?_⟩, ?_, ?_⟩
  · intro s hs
    simp [canonicalValidityWindow] at hs
  · intro h
    exact (by decide : ¬ (5 : Time) ≤ 4) h.2.2.1
  · intro h
    exact (by decide : ¬ (51 : Time) ≤ 50) h.2.2.2.1
  · intro s hs
    have h : (20 : Time) = s := Option.some.inj hs
    subst h
    decide
  · intro h
    exact (by decide : ¬ (20 : Time) < 20) (h.2.2.2.2 20 rfl)
  · intro h
    exact (by decide : ¬ (30 : Time) < 20) (h.2.2.2.2 20 rfl)

/-- Witness (Test A): validity on the common path composed with
sound issuance and provenance binding at the gate decision time 10:
the credential the gate's evidence supports is current then. -/
theorem witness_1886 :
    CredentialValidAt canonicalCredential canonicalValidityWindow 10 ∧
      IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved :=
  ⟨credentialValidity1886_PARTIAL.1, credentialIssuance1884_PARTIAL.1,
    claimProvenanceBinding1885_PARTIAL.1, valid_recognition_case.2.2.1⟩

/-- Validity with the expiry leg dropped. -/
def ValidWithoutExpiry (cred : Credential) (w : ValidityWindow)
    (t : Time) : Prop :=
  w.issuedAt = cred.issuedAt ∧ w.expiresAt = cred.expiresAt ∧
    w.issuedAt ≤ t ∧
    (∀ s : Time, w.suspendedFrom = some s → t < s)

/-- NEGATIVE (Test B, dropped hypothesis: expiry; plan negative).
Drop expiry and the canonical credential is "valid" at time 51 and
at time 1000. With expiry it is not current at 51, although its
issuance remains sound and its attestation authentic: expiry is
load-bearing, and the Stage 1815 evidence window fails the same way
at time 100. -/
theorem expired_credential_NEGATIVE :
    ValidWithoutExpiry canonicalCredential canonicalValidityWindow 51 ∧
      ValidWithoutExpiry canonicalCredential canonicalValidityWindow 1000 ∧
      ¬ CredentialValidAt canonicalCredential canonicalValidityWindow 51 ∧
      IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      AuthenticAttestation canonicalAttestation ∧
      ¬ Admissible canonicalEvidence rulebookV1 100 := by
  refine ⟨⟨rfl, rfl, by decide, ?_⟩, ⟨rfl, rfl, by decide, ?_⟩,
    credentialValidity1886_PARTIAL.2.2.1,
    credentialIssuance1884_PARTIAL.1, rfl, window_leg_NEGATIVE.1⟩
  · intro s hs
    simp [canonicalValidityWindow] at hs
  · intro s hs
    simp [canonicalValidityWindow] at hs

/-- Hollow audit (Test D): one credential, valid at 10, expired at
51, suspended at 30 under the suspended window. Validity is a
relation to window and time, not a credential field; and a
suspended credential's issuance was still sound when made. -/
theorem validity_not_a_field_hollow :
    CredentialValidAt canonicalCredential canonicalValidityWindow 10 ∧
      ¬ CredentialValidAt canonicalCredential canonicalValidityWindow 51 ∧
      ¬ CredentialValidAt canonicalCredential suspendedValidityWindow 30 ∧
      IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      canonicalCredential.expiresAt = 50 :=
  ⟨credentialValidity1886_PARTIAL.1,
    credentialValidity1886_PARTIAL.2.2.1,
    credentialValidity1886_PARTIAL.2.2.2.2.2,
    credentialIssuance1884_PARTIAL.1, rfl⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.credentialValidity1886_PARTIAL
#print axioms InstitutionalAccessControl.witness_1886
#print axioms InstitutionalAccessControl.expired_credential_NEGATIVE
#print axioms InstitutionalAccessControl.validity_not_a_field_hollow
