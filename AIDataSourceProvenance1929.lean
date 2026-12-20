/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import VerifiableInferenceCapstone1928
import ClaimProvenanceBinding1885

/-!
# AI data source provenance (Stage 1929, Wave VII)

Plan: record where each input or retrieved item originated.
A source item names its document, passage, stated value, origin and
authentication status; its encoding is committed through the Stage
1890 interface (via Wave VI). Provenance is composed with Stage 1885
`ProvenanceBound` / `provenance_not_truth_hollow`: authenticated
provenance is not truth, and an unauthenticated source does not
become authoritative by being recorded (plan evidence-failure test).
Whether the origin really observed what it states is OPEN.

**Status: PARTIAL.** Counts 0 closed-conditional / 2
NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace VerifiableAI

open InstitutionalAccessControl

/-- One retrieved source item with its provenance legs. -/
structure SourceItem where
  docId : Nat
  passageId : Nat
  statedValue : Nat
  origin : Nat
  authenticated : Bool
  deriving DecidableEq, Repr

def boolCode : Bool → Nat
  | true => 1
  | false => 0

def encodeSource (s : SourceItem) : Nat :=
  (((s.docId * 100 + s.passageId) * 100 + s.statedValue) * 100 +
    s.origin) * 10 + boolCode s.authenticated

def sourceCommitment (s : SourceItem) : Nat :=
  identityCommitment.commit (encodeSource s) 0

def verifySourceOpening (com : Nat) (s : SourceItem) : Bool :=
  identityCommitment.verifyOpen com (encodeSource s) 0

/-- Canonical source A: document 101, passage 1, states 5 (the
executed output of Wave VI), origin 7, authenticated. -/
def canonicalSourceA : SourceItem :=
  { docId := 101, passageId := 1, statedValue := 5, origin := 7,
    authenticated := true }

/-- Canonical source B: document 102, passage 1, states 6 (the
correct answer of Stage 1928), origin 8, authenticated. The pair
A/B is the contradiction carried through Wave VII. -/
def canonicalSourceB : SourceItem :=
  { docId := 102, passageId := 1, statedValue := 6, origin := 8,
    authenticated := true }

def unauthenticatedSourceA : SourceItem :=
  { canonicalSourceA with authenticated := false }

/-- Provenance record check: opening verifies and authentication
leg holds. Each leg named; neither leg is truth. -/
def provenanceRecorded (s : SourceItem) : Bool :=
  verifySourceOpening (sourceCommitment s) s && s.authenticated

/-- Headline (PARTIAL as a stage): canonical sources A and B have
recorded, authenticated provenance; Stage 1885 provenance binding
holds on its canonical path and its provenance-is-not-truth
separation is composed exactly; tampering with value or origin
fails the opening. -/
theorem aiDataSourceProvenance1929_PARTIAL :
    provenanceRecorded canonicalSourceA = true ∧
    provenanceRecorded canonicalSourceB = true ∧
    ProvenanceBound canonicalCredential canonicalSourceHistory ∧
    (∃ (w : World) (r : Record) (ev : EvidenceRecord),
      ProvenanceSound ev r ∧ ev.event = herdEvent ∧
        ¬ EventExists w herdEvent) ∧
    verifySourceOpening (sourceCommitment canonicalSourceA)
        { canonicalSourceA with statedValue := 9 } = false ∧
    verifySourceOpening (sourceCommitment canonicalSourceA)
        { canonicalSourceA with origin := 9 } = false :=
  ⟨by decide, by decide, claimProvenanceBinding1885_PARTIAL.1,
    provenance_not_truth_hollow.2.2, by decide, by decide⟩

/-- Witness (Test A): A states the executed output 5, B states the
correct answer 6, both authenticated with distinct commitments. -/
theorem witness_1929 :
    canonicalSourceA.statedValue =
      execute canonicalManifest canonicalRequest canonicalSemantics ∧
    canonicalSourceB.statedValue = correctAnswer1928 ∧
    sourceCommitment canonicalSourceA ≠
      sourceCommitment canonicalSourceB := by
  decide

/-- NEGATIVE (Test B, authentication leg dropped): without the
authentication leg the unauthenticated copy opens its own
commitment exactly as A does, and Stage 1885's unauthenticated
history likewise fails full binding only through that leg. Recorded
provenance without authentication does not make a source
authoritative. -/
theorem source_authentication_drop_NEGATIVE :
    verifySourceOpening (sourceCommitment unauthenticatedSourceA)
        unauthenticatedSourceA = true ∧
    provenanceRecorded unauthenticatedSourceA = false ∧
    ¬ ProvenanceBound canonicalCredential unauthenticatedHistory :=
  ⟨by decide, by decide, provenance_not_truth_hollow.2.1⟩

/-- Hollow audit (Test D): flipping passage, value or authentication
flips the commitment; provenance is computed, not supplied. -/
theorem source_not_supplied_hollow :
    sourceCommitment canonicalSourceA ≠
      sourceCommitment { canonicalSourceA with passageId := 2 } ∧
    sourceCommitment canonicalSourceA ≠
      sourceCommitment unauthenticatedSourceA := by
  decide

#print axioms VerifiableAI.aiDataSourceProvenance1929_PARTIAL
#print axioms VerifiableAI.source_authentication_drop_NEGATIVE
#print axioms VerifiableAI.witness_1929

end VerifiableAI
