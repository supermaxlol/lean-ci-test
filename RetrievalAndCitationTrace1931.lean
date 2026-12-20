/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DatasetAndCorpusSnapshot1930

/-!
# Retrieval and citation trace (Stage 1931, Wave VII)

Plan: record which documents and passages were retrieved. A trace
names the snapshot version, the query code and the retrieved
(document, passage) pairs; it is valid against a snapshot only if
the version matches and every retrieved pair is present in that
snapshot (Stage 1930). A trace citing a passage outside the
committed snapshot is rejected even though the trace record itself
is well-formed (NEGATIVE). Retrieval relevance/ranking quality and
whether retrieval actually ran as recorded are OPEN.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

structure RetrievalTrace where
  snapshotVersion : Nat
  queryCode : Nat
  retrieved : List (Nat × Nat)
  deriving DecidableEq, Repr

def pairOfSource (s : SourceItem) : Nat × Nat :=
  (s.docId, s.passageId)

def pairMatches (p : Nat × Nat) (s : SourceItem) : Bool :=
  pairOfSource s == p

def pairInSnapshot (snap : CorpusSnapshot) (p : Nat × Nat) : Bool :=
  snap.items.any (pairMatches p)

def allPairsInSnapshot (snap : CorpusSnapshot) :
    List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => pairInSnapshot snap p && allPairsInSnapshot snap ps

/-- Trace validity: version leg and every-retrieved-pair-present
leg, both named. -/
def traceValid (snap : CorpusSnapshot) (t : RetrievalTrace) :
    Bool :=
  (t.snapshotVersion == snap.version) &&
    allPairsInSnapshot snap t.retrieved

/-- Canonical trace: against snapshot version 1, query 42,
retrieved exactly documents 101 and 102, passage 1 each. -/
def canonicalTrace : RetrievalTrace :=
  { snapshotVersion := 1, queryCode := 42,
    retrieved := [(101, 1), (102, 1)] }

def fabricatedTrace : RetrievalTrace :=
  { canonicalTrace with retrieved := [(101, 1), (999, 1)] }

/-- Headline (PARTIAL as a stage): the canonical trace is valid
against the canonical snapshot; a fabricated passage, a wrong
passage of a real document and a version mismatch each invalidate
the trace. -/
theorem retrievalAndCitationTrace1931_canonical_check_PARTIAL :
    traceValid canonicalSnapshot canonicalTrace = true ∧
    traceValid canonicalSnapshot fabricatedTrace = false ∧
    traceValid canonicalSnapshot
        { canonicalTrace with retrieved := [(101, 2)] } = false ∧
    traceValid canonicalSnapshot
        { canonicalTrace with snapshotVersion := 2 } = false := by
  decide

/-- Witness (Test A): both retrieved pairs are exactly the pairs of
the snapshot members A and B (Stage 1930 membership composed). -/
theorem witness_1931 :
    pairOfSource canonicalSourceA = (101, 1) ∧
    pairOfSource canonicalSourceB = (102, 1) ∧
    canonicalSourceA ∈ canonicalSnapshot.items ∧
    traceValid canonicalSnapshot canonicalTrace = true := by
  decide

/-- NEGATIVE (Test B, snapshot leg dropped): the fabricated trace
is internally well-formed -- version matches, pairs are recorded --
yet cites a passage that was never in the committed snapshot. A
retrieval record alone does not establish that the cited passage
existed in the corpus. -/
theorem trace_without_snapshot_NEGATIVE :
    fabricatedTrace.snapshotVersion = canonicalSnapshot.version ∧
    (999, 1) ∈ fabricatedTrace.retrieved ∧
    fabricatedSource ∉ canonicalSnapshot.items ∧
    traceValid canonicalSnapshot fabricatedTrace = false := by
  decide

/-- Hollow audit (Test D): flipping one retrieved pair or the
version flips validity; validity is computed against the snapshot. -/
theorem trace_not_supplied_hollow :
    traceValid canonicalSnapshot canonicalTrace ≠
      traceValid canonicalSnapshot fabricatedTrace ∧
    traceValid canonicalSnapshot canonicalTrace ≠
      traceValid canonicalSnapshot
        { canonicalTrace with snapshotVersion := 9 } := by
  decide

#print axioms VerifiableAI.retrievalAndCitationTrace1931_canonical_check_PARTIAL
#print axioms VerifiableAI.trace_without_snapshot_NEGATIVE
#print axioms VerifiableAI.witness_1931

end VerifiableAI
