/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EvidenceGroundedOutputCapstone1936

/-!
# Training data lineage (Stage 1937, Wave VIII)

Plan: track declared training-data sources and transformations.
Wave VIII verifies more than the model's last computational step,
and this first leg is deliberately narrow: a lineage record names
the model identity it belongs to (Stage 1922), each declared
training source with origin, transformation code and authentication
leg, and is committed through the Stage 1890 interface. Declared
lineage is not verified lineage: recording a source does not
establish that the source was lawfully obtained, accurately
described, or actually used in training, and it is a different
object from the Stage 1930 retrieval corpus snapshot (training
inputs versus retrieved evidence), bridged here only by composing
the Stage 1936 evidence certificate on the same canonical model.
Whether declared sources match real training data is OPEN.

**Status: PARTIAL.** Counts 0 closed-conditional / 2
NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace VerifiableAI

open InstitutionalAccessControl

/-- One declared training-data source: identity, origin,
transformation applied, and the authentication leg. -/
structure TrainingSource where
  sourceId : Nat
  origin : Nat
  transformCode : Nat
  authenticated : Bool
  deriving DecidableEq, Repr

/-- Declared lineage for one model identity. -/
structure TrainingLineage where
  modelFamily : Nat
  modelVersion : Nat
  sources : List TrainingSource
  deriving DecidableEq, Repr

def encodeTrainingSource (s : TrainingSource) : Nat :=
  (((s.sourceId * 100 + s.origin) * 100 + s.transformCode) * 10) +
    boolCode s.authenticated

def encodeTrainingStep (acc : Nat) (s : TrainingSource) : Nat :=
  acc * 100000 + encodeTrainingSource s + 1

def encodeLineage (l : TrainingLineage) : Nat :=
  ((l.modelFamily * 100 + l.modelVersion) * 100000000) +
    l.sources.foldl encodeTrainingStep 7

def lineageCommitment (l : TrainingLineage) : Nat :=
  identityCommitment.commit (encodeLineage l) 0

def verifyLineageOpening (com : Nat) (l : TrainingLineage) : Bool :=
  identityCommitment.verifyOpen com (encodeLineage l) 0

/-- A source leg is recorded only when authenticated and its
transformation is declared (nonzero code). -/
def trainingSourceRecorded (s : TrainingSource) : Bool :=
  s.authenticated && !(s.transformCode == 0)

def lineageSourcesRecorded : List TrainingSource → Bool
  | [] => true
  | s :: ss => trainingSourceRecorded s && lineageSourcesRecorded ss

/-- Lineage completeness in-model: nonempty, every source recorded,
and the record opens its own commitment. Completeness of the
declaration, not truth of the declaration. -/
def lineageNonempty : List TrainingSource → Bool
  | [] => false
  | _ :: _ => true

def lineageComplete (l : TrainingLineage) : Bool :=
  lineageNonempty l.sources && lineageSourcesRecorded l.sources &&
    verifyLineageOpening (lineageCommitment l) l

/-- Canonical declared lineage for the canonical model (10, 1):
two authenticated sources with declared transformations. -/
def canonicalLineage : TrainingLineage :=
  { modelFamily := 10, modelVersion := 1,
    sources :=
      [ { sourceId := 201, origin := 7, transformCode := 1,
          authenticated := true },
        { sourceId := 202, origin := 8, transformCode := 2,
          authenticated := true } ] }

def unauthenticatedLineage : TrainingLineage :=
  { canonicalLineage with
    sources :=
      [ { sourceId := 201, origin := 7, transformCode := 1,
          authenticated := false },
        { sourceId := 202, origin := 8, transformCode := 2,
          authenticated := true } ] }

/-- Headline (PARTIAL as a stage): the canonical declared lineage
is complete in-model and names exactly the canonical model identity
(Stage 1922 composed); the Stage 1936 evidence trail for that same
model verifies as a separate leg; tampering with a declared origin
fails the lineage opening. Training lineage and retrieval evidence
are two records about one model, neither establishing the other. -/
theorem trainingDataLineage1937_canonical_check_PARTIAL :
    lineageComplete canonicalLineage = true ∧
    canonicalLineage.modelFamily = canonicalIdentity.family ∧
    canonicalLineage.modelVersion = canonicalIdentity.version ∧
    canonicalCertificate.executionVerified = true ∧
    canonicalCertificate.factualTruthEstablished = false ∧
    verifyLineageOpening (lineageCommitment canonicalLineage)
        { canonicalLineage with
          sources :=
            [ { sourceId := 201, origin := 9, transformCode := 1,
                authenticated := true },
              { sourceId := 202, origin := 8, transformCode := 2,
                authenticated := true } ] } = false := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact evidenceGroundedOutputCapstone1936_PARTIAL.2.1

/-- Witness (Test A): both declared sources are recorded, the
lineage belongs to the model whose execution is 5, and the two
sources have distinct encodings. -/
theorem witness_1937 :
    lineageSourcesRecorded canonicalLineage.sources = true ∧
    execute canonicalManifest canonicalRequest canonicalSemantics =
      5 ∧
    encodeTrainingSource
        { sourceId := 201, origin := 7, transformCode := 1,
          authenticated := true } ≠
      encodeTrainingSource
        { sourceId := 202, origin := 8, transformCode := 2,
          authenticated := true } := by
  decide

/-- NEGATIVE (Test B, authentication/transformation legs dropped):
the unauthenticated lineage still opens its own commitment exactly
as the canonical one does, yet it is not complete; an undeclared
transformation likewise breaks completeness. A recorded declaration
without those legs does not become verified training history, just
as Stage 1885/1929 provenance without authentication is not
authority. -/
theorem lineage_declaration_not_verification_NEGATIVE :
    verifyLineageOpening (lineageCommitment unauthenticatedLineage)
        unauthenticatedLineage = true ∧
    lineageComplete unauthenticatedLineage = false ∧
    lineageComplete
        { canonicalLineage with
          sources :=
            [ { sourceId := 201, origin := 7, transformCode := 0,
                authenticated := true } ] } = false ∧
    lineageComplete
        { canonicalLineage with sources := [] } = false := by
  decide

/-- Hollow audit (Test D): flipping origin, transformation or
authentication flips the commitment or completeness; lineage status
is computed from the declared legs. -/
theorem lineage_not_supplied_hollow :
    lineageCommitment canonicalLineage ≠
      lineageCommitment unauthenticatedLineage ∧
    lineageComplete canonicalLineage ≠
      lineageComplete unauthenticatedLineage := by
  decide

#print axioms VerifiableAI.trainingDataLineage1937_canonical_check_PARTIAL
#print axioms VerifiableAI.lineage_declaration_not_verification_NEGATIVE
#print axioms VerifiableAI.witness_1937

end VerifiableAI
