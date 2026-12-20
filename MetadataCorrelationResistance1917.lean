/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IssuerVerifierCollusionModel1916

/-!
# Metadata correlation resistance (Stage 1917, Wave V)

Plan: account for timing, status, network and presentation metadata.
The permitted metadata view coarsens presentation time to a bucket,
carries only the public status epoch, and suppresses the network
tag; exact timing, network identity and a global identifier in
metadata are the correlation channels, shown as NEGATIVEs. Bucket
boundaries still leak coarse timing: stated as residue, not hidden.

Overlap audit (exact): composes Stage 1916 `joinedView`, Stage 1903
`statusView` / `witnessSnapshot`, Stage 1913 `pairwiseId` /
`globalId`, Stage 1904 `eligibilityView`. No earlier module models
presentation metadata; Stage 1902 context fields are proof inputs,
not observed metadata.

**Status: PARTIAL (conditional).** Real network anonymity, traffic
analysis and implementation side channels are OPEN. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Raw observed metadata of one presentation: exact time, network
tag, status epoch, and the identifier shown. -/
structure RawMetadata where
  exactTime : Nat
  networkTag : Nat
  statusEpoch : Nat
  shownId : Nat
  deriving DecidableEq, Repr

/-- The permitted metadata view: coarsened time bucket and public
status epoch only. No network tag, no identifier field. -/
structure MetadataView where
  timeBucket : Nat
  statusEpoch : Nat
  deriving DecidableEq, Repr

def metadataView (raw : RawMetadata) : MetadataView :=
  ⟨raw.exactTime / 100, raw.statusEpoch⟩

/-- Canonical presentation metadata: time 1001 on network 77 in the
registry relationship, status epoch 10. -/
def canonicalRaw : RawMetadata :=
  ⟨1001, 77, witnessSnapshot.epoch, pairwiseId 42 registryRel⟩

def secondRaw : RawMetadata :=
  ⟨1099, 88, witnessSnapshot.epoch, pairwiseId 42 bankRel⟩

/-- Witness (Test A): two presentations at different exact times, on
different networks, in different relationships, have the identical
permitted metadata view, while the joined issuer-verifier view
discloses nothing. -/
theorem witness_1917 :
    metadataView canonicalRaw = metadataView secondRaw ∧
      metadataView canonicalRaw = ⟨10, 10⟩ ∧
      (joinedView witnessCred canonicalGateContext witnessSnapshot 42
          registryRel).verifierView.disclosed = [] ∧
      proofValidFor witnessCred = true := by
  refine ⟨by decide, by decide, by decide, witness_1913.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named). Raw metadata
distinguishes the two presentations by exact time and network; a
global identifier in metadata joins registry and bank records; and
coarsening has a boundary residue, times 1099 and 1100 fall in
different buckets, so coarse timing still leaks. -/
theorem metadata_channel_NEGATIVE :
    canonicalRaw ≠ secondRaw ∧
      canonicalRaw.exactTime ≠ secondRaw.exactTime ∧
      canonicalRaw.networkTag ≠ secondRaw.networkTag ∧
      globalId 42 = globalId 42 ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      metadataView ⟨1099, 77, 10, 0⟩ ≠ metadataView ⟨1100, 77, 10, 0⟩ := by
  refine ⟨by decide, by decide, by decide, rfl, witness_1913.1,
    by decide⟩

/-- Privacy test: the metadata view does not determine exact time,
network or relationship; the two raw records differ in all three
and share one view. -/
theorem metadata_privacy_not_determining :
    metadataView canonicalRaw = metadataView secondRaw ∧
      canonicalRaw.exactTime ≠ secondRaw.exactTime ∧
      canonicalRaw.shownId ≠ secondRaw.shownId := by
  decide

/-- Hollow audit (Test D): the view is computed by coarsening;
moving the presentation to a later bucket or a later status epoch
changes it, so it is not a supplied constant. -/
theorem metadata_not_supplied_hollow :
    metadataView canonicalRaw = ⟨10, 10⟩ ∧
      metadataView { canonicalRaw with exactTime := 2001 } = ⟨20, 10⟩ ∧
      metadataView { canonicalRaw with statusEpoch := 11 } = ⟨10, 11⟩ := by
  decide

/-- Headline, PARTIAL conditional: permitted metadata is a coarsened
bucket and public epoch only; exact timing, network tags and global
identifiers are the named correlation channels, bucket-boundary
leakage retained as residue. -/
theorem metadataCorrelationResistance1917_canonical_check_PARTIAL :
    metadataView canonicalRaw = metadataView secondRaw ∧
      canonicalRaw ≠ secondRaw ∧
      metadataView ⟨1099, 77, 10, 0⟩
        ≠ metadataView ⟨1100, 77, 10, 0⟩ ∧
      canonicalReceipt.disclosed = [] :=
  ⟨witness_1917.1, metadata_channel_NEGATIVE.1,
    metadata_channel_NEGATIVE.2.2.2.2.2, witness_1913.2.2.2.2.2.2⟩

#print axioms CrossInstitutionPrivacy.metadataCorrelationResistance1917_canonical_check_PARTIAL
#print axioms CrossInstitutionPrivacy.metadata_channel_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1917

end CrossInstitutionPrivacy
