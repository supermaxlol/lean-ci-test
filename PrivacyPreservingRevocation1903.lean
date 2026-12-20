/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContextBindingAndAntiReplay1902

/-!
# Privacy-preserving revocation (Stage 1903, Wave III)

Plan: establish current credential status without exposing
every presentation to the issuer. Status is checked locally
against a published snapshot (epoch, revoked ids, accumulator
tag): the check's inputs are the snapshot and the credential,
with no verifier, purpose or presentation field, so in-model the
issuer receives nothing per presentation and the status view is
identical across contexts. How snapshots are distributed, and
metadata correlation through timing or fetching, are Wave V
(1913-1920) questions and remain OPEN here; a stale snapshot and
a revoked credential are both rejected, per the plan's
expiry/revocation test.

Overlap audit (exact): Phase A Stage 1816 recognition state
machine and Stage 1815 admissibility windows govern institutional
recognition state, not credential revocation status; no
duplication. The bridge section below joins `StatusSnapshot` and
`checkStatus` to Stage 1886 `InstitutionalAccessControl.ValidityWindow`
and `CredentialValidAt` (reached through the Stage 1897 imports).
Preserved: the checked time (snapshot epoch equals current epoch
equals validity time), credential identity through the Stage 1897
credential bridge, and non-revocation alongside window validity as
separate legs. Lost: the accumulator tag and the revoked list beyond
this credential (no Wave I field), and issuance time, expiry time
and suspension time as exact values (the snapshot carries one epoch,
not a window). Neither leg implies the other, proved in the
NEGATIVE. No superseded index
draft for 1903: 0 keep as-is.

**Status: PARTIAL (conditional crypto).** Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- A published status snapshot: the epoch it speaks for, the
revoked credential ids at that epoch, and an accumulator tag
standing for the authenticated status structure. -/
structure StatusSnapshot where
  epoch : Nat
  revokedIds : List Nat
  accumulator : Nat
  deriving DecidableEq, Repr

/-- Local status check: current epoch and not revoked. Note the
argument list: snapshot and credential only. No verifier,
purpose or nonce can be reported to the issuer by this check. -/
def checkStatus (currentEpoch : Nat) (snap : StatusSnapshot)
    (cred : Credential) : Bool :=
  snap.epoch == currentEpoch && !(cred.id ∈ snap.revokedIds)

/-- What a presentation reveals about status: epoch, the Boolean
outcome and the public accumulator. No credential id field. -/
structure StatusProofView where
  epoch : Nat
  notRevoked : Bool
  accumulator : Nat
  deriving DecidableEq, Repr

def statusView (snap : StatusSnapshot) (cred : Credential) :
    StatusProofView where
  epoch := snap.epoch
  notRevoked := !(cred.id ∈ snap.revokedIds)
  accumulator := snap.accumulator

/-- Canonical snapshot at epoch 10 revoking credentials 8 and 9;
the witness credential 7 is live. -/
def witnessSnapshot : StatusSnapshot where
  epoch := 10
  revokedIds := [8, 9]
  accumulator := 424242

theorem witness_1903 :
    checkStatus 10 witnessSnapshot witnessCred = true ∧
      statusView witnessSnapshot witnessCred
        = ⟨10, true, 424242⟩ := by
  decide

/-- NEGATIVE, revocation and staleness: a revoked credential
fails at the current epoch, and a live credential fails against
a stale snapshot, so neither leg can be dropped. -/
theorem revocation_drop_NEGATIVE :
    checkStatus 10 witnessSnapshot
        { witnessCred with id := 8 } = false ∧
      checkStatus 11 witnessSnapshot witnessCred = false ∧
      (statusView witnessSnapshot
        { witnessCred with id := 9 }).notRevoked = false := by
  decide

/-- No issuer presentation exposure in-model: the status view
is a function of snapshot and credential alone, hence identical
whatever verifier, purpose, rule version or nonce the
presentation is bound to. The issuer-side observation channel
that per-presentation lookup would create does not exist in
this interface; distribution metadata is the OPEN residue.
The status leg as it appears inside a context-bound
presentation: the context is accepted as an argument precisely
to show it cannot influence, or be leaked through, this leg. -/
def statusViewInContext (_ctx : ProofContext)
    (snap : StatusSnapshot) (cred : Credential) :
    StatusProofView :=
  statusView snap cred

theorem status_view_context_independent
    (snap : StatusSnapshot) (cred : Credential)
    (ctx₁ ctx₂ : ProofContext) :
    statusViewInContext ctx₁ snap cred
      = statusViewInContext ctx₂ snap cred :=
  rfl

/-- Privacy test: two credentials with the same id but different
holders and private attributes give the identical status view,
and the view carries no id, so status alone does not determine
whose credential was presented beyond the public snapshot. -/
theorem revocation_privacy_view_not_determining :
    statusView witnessSnapshot witnessCred
      = statusView witnessSnapshot
          { { witnessCred with holder := 99 } with
              attrs := [(Attr.age, 44), (Attr.govId, 111999),
                (Attr.address, 222555),
                (Attr.birthDate, 19800101)] } ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 44 := by
  decide

/-- Hollow audit: status is computed from the snapshot; adding
the witness id to the revoked list flips the same credential
from live to revoked at the same epoch. -/
theorem revocation_not_supplied_hollow :
    checkStatus 10 witnessSnapshot witnessCred = true ∧
      checkStatus 10
        { witnessSnapshot with revokedIds := [7, 8, 9] }
        witnessCred = false := by
  decide

/-- Headline, PARTIAL conditional crypto: current status
established locally from a snapshot, revoked and stale cases
rejected, and no per-presentation issuer exposure in the
interface. -/
theorem privacyPreservingRevocation1903_canonical_check_PARTIAL :
    checkStatus 10 witnessSnapshot witnessCred = true ∧
    checkStatus 10 witnessSnapshot { witnessCred with id := 8 }
      = false ∧
    checkStatus 11 witnessSnapshot witnessCred = false ∧
    statusView witnessSnapshot witnessCred = ⟨10, true, 424242⟩ :=
  ⟨witness_1903.1, revocation_drop_NEGATIVE.1,
    revocation_drop_NEGATIVE.2.1, witness_1903.2⟩


/-! ## Wave III to Wave I bridge (Stage 1903 rewiring)

Bridge, not identification, between snapshot status and validity
window. Preserved: checked time and credential identity. Lost:
accumulator and other revoked ids on this side; exact issuance,
expiry and suspension times on the Wave I side. -/

def StatusValidityBridge1903 (snap : StatusSnapshot)
    (cred : Credential)
    (d : InstitutionalAccessControl.Credential)
    (t : Nat) : Prop :=
  CredentialBridge1897 cred d ∧ snap.epoch = t ∧
    checkStatus t snap cred = true

/-- Bridge theorem: a bridged credential that passes the local
status check at time `t` and is valid at `t` under its Wave I window
is both non-revoked at the snapshot epoch and current under the
window, with the two times equal. The status leg is unpacked from
`checkStatus`; the validity leg is the Stage 1886 relation itself,
composed not collapsed. -/
theorem status_validity_bridge_1903 (snap : StatusSnapshot)
    (cred : Credential)
    (d : InstitutionalAccessControl.Credential)
    (w : InstitutionalAccessControl.ValidityWindow) (t : Nat)
    (h : StatusValidityBridge1903 snap cred d t)
    (hvalid : InstitutionalAccessControl.CredentialValidAt d w t) :
    cred.id ∉ snap.revokedIds ∧ snap.epoch = t ∧
      InstitutionalAccessControl.CredentialValidAt d w t ∧
      t ≤ w.expiresAt := by
  obtain ⟨-, hepoch, hcheck⟩ := h
  have hnot : cred.id ∉ snap.revokedIds := by
    intro hmem
    unfold checkStatus at hcheck
    simp [hmem] at hcheck
  exact ⟨hnot, hepoch, hvalid, hvalid.2.2.2.1⟩

/-- Witness (Test A) applying the bridge, composed with Stage 1886
`credentialValidity1886_PARTIAL`: the bridged credential passes the
canonical snapshot check at epoch 10 and its Wave I counterpart is
valid at time 10 under the canonical window, with expiry 50. -/
theorem witness_1903_waveI_bridge :
    StatusValidityBridge1903 witnessSnapshot bridgeCred1897
        InstitutionalAccessControl.canonicalCredential 10 ∧
      bridgeCred1897.id ∉ witnessSnapshot.revokedIds ∧
      InstitutionalAccessControl.CredentialValidAt
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalValidityWindow 10 ∧
      (10 : Nat) ≤
        InstitutionalAccessControl.canonicalValidityWindow.expiresAt := by
  have hbridge : StatusValidityBridge1903 witnessSnapshot
      bridgeCred1897
      InstitutionalAccessControl.canonicalCredential 10 :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide⟩
  have h := status_validity_bridge_1903 witnessSnapshot bridgeCred1897
    InstitutionalAccessControl.canonicalCredential
    InstitutionalAccessControl.canonicalValidityWindow 10 hbridge
    InstitutionalAccessControl.credentialValidity1886_PARTIAL.1
  exact ⟨hbridge, h.1, h.2.2.1, h.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypotheses: each leg in turn).
Status does not imply validity: a snapshot at epoch 51 passes the
bridged credential while the Wave I window has expired. Validity
does not imply status: at time 10 the window is valid while a
snapshot revoking id 1 rejects the same credential. Same model, one
named leg dropped each way (Stage 1886 headline applied). -/
theorem status_validity_bridge_drop_NEGATIVE :
    checkStatus 51 { witnessSnapshot with epoch := 51 }
        bridgeCred1897 = true ∧
      ¬ InstitutionalAccessControl.CredentialValidAt
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalValidityWindow 51 ∧
      InstitutionalAccessControl.CredentialValidAt
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalValidityWindow 10 ∧
      checkStatus 10
        { witnessSnapshot with revokedIds := [1, 8, 9] }
        bridgeCred1897 = false := by
  refine ⟨by decide,
    InstitutionalAccessControl.credentialValidity1886_PARTIAL.2.2.1,
    InstitutionalAccessControl.credentialValidity1886_PARTIAL.1,
    by decide⟩

/-- Hollow audit (Test D): neither conclusion is a supplied field
of the other object. Adding the bridged id to the revoked list
flips the status check while Wave I validity at the same time is
unchanged, and the suspended window variant is valid at 10 and not
at 20 while the snapshot epoch is fixed. Status and validity are
computed from different objects. -/
theorem status_validity_bridge_not_supplied_hollow :
    checkStatus 10 witnessSnapshot bridgeCred1897 = true ∧
      checkStatus 10
        { witnessSnapshot with revokedIds := [1, 8, 9] }
        bridgeCred1897 = false ∧
      InstitutionalAccessControl.CredentialValidAt
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.suspendedValidityWindow 10 ∧
      ¬ InstitutionalAccessControl.CredentialValidAt
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.suspendedValidityWindow 20 :=
  ⟨by decide, by decide,
    InstitutionalAccessControl.credentialValidity1886_PARTIAL.2.2.2.1,
    InstitutionalAccessControl.credentialValidity1886_PARTIAL.2.2.2.2.1⟩

#print axioms PrivateEligibility.status_validity_bridge_1903
#print axioms PrivateEligibility.witness_1903_waveI_bridge
#print axioms PrivateEligibility.status_validity_bridge_drop_NEGATIVE
#print axioms PrivateEligibility.status_validity_bridge_not_supplied_hollow
#print axioms PrivateEligibility.privacyPreservingRevocation1903_canonical_check_PARTIAL
#print axioms PrivateEligibility.revocation_drop_NEGATIVE
#print axioms PrivateEligibility.witness_1903

end PrivateEligibility
