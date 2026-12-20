/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ToolExecutionProvenance1932

/-!
# Claim-evidence graph (Stage 1933, Wave VII)

Plan: link individual output claims to supporting evidence
references. An output claim states a value; an evidence link ties a
claim to a (document, passage) pair. A link is evidence-backed only
if it is in the graph, the pair was retrieved (Stage 1931), the
source is in the committed snapshot (Stage 1930) and the source's
stated value equals the claim's value. The canonical output claim
(value 5, the executed output) is backed by source A; a fabricated
claim (value 9) linked to the same passage is not. Semantic support
beyond stated-value equality is Stage 1934 / human review, OPEN here.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

structure OutputClaim where
  claimId : Nat
  statedValue : Nat
  deriving DecidableEq, Repr

structure EvidenceLink where
  claimId : Nat
  docId : Nat
  passageId : Nat
  deriving DecidableEq, Repr

/-- Canonical output claim: claim 1 states 5, the executed output. -/
def canonicalClaim : OutputClaim :=
  { claimId := 1, statedValue := 5 }

def fabricatedClaim : OutputClaim :=
  { claimId := 2, statedValue := 9 }

def linkToA (claimId : Nat) : EvidenceLink :=
  { claimId := claimId, docId := 101, passageId := 1 }

def linkToB (claimId : Nat) : EvidenceLink :=
  { claimId := claimId, docId := 102, passageId := 1 }

def canonicalGraph : List EvidenceLink :=
  [linkToA 1, linkToB 1, linkToA 2]

def linkMatchesSource (l : EvidenceLink) (s : SourceItem) : Bool :=
  (s.docId == l.docId) && (s.passageId == l.passageId)

def sourceForLink (snap : CorpusSnapshot) (l : EvidenceLink) :
    Option SourceItem :=
  snap.items.find? (linkMatchesSource l)

/-- Evidence-backed link: in graph, retrieved, in snapshot, and
stated values agree. Every leg named. -/
def linkBacked (snap : CorpusSnapshot) (t : RetrievalTrace)
    (graph : List EvidenceLink) (claim : OutputClaim)
    (l : EvidenceLink) : Bool :=
  (l.claimId == claim.claimId) &&
    graph.contains l &&
    t.retrieved.contains (l.docId, l.passageId) &&
    match sourceForLink snap l with
    | some s => s.statedValue == claim.statedValue
    | none => false

/-- Headline (PARTIAL as a stage): claim 1 is backed by source A;
the fabricated claim 2 linked to the same passage is not backed
(value leg); claim 1 linked to source B is not backed either
(B states 6); a link absent from the graph is not backed. -/
theorem claimEvidenceGraph1933_canonical_check_PARTIAL :
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToA 1) = true ∧
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        fabricatedClaim (linkToA 2) = false ∧
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToB 1) = false ∧
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim
        { claimId := 1, docId := 999, passageId := 1 } = false := by
  decide

/-- Witness (Test A): the backed claim's value is the executed
output and the tool's returned value on the canonical path. -/
theorem witness_1933 :
    canonicalClaim.statedValue =
      execute canonicalManifest canonicalRequest canonicalSemantics ∧
    canonicalClaim.statedValue = canonicalToolCall.outputValue ∧
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToA 1) = true := by
  decide

/-- NEGATIVE (Test B, value leg dropped): graph membership,
retrieval and snapshot presence all hold for the fabricated claim's
link, yet the claim is not backed. A claim-evidence link existing
in the graph does not establish support when the values disagree. -/
theorem link_existence_not_support_NEGATIVE :
    canonicalGraph.contains (linkToA 2) = true ∧
    canonicalTrace.retrieved.contains (101, 1) = true ∧
    canonicalSourceA ∈ canonicalSnapshot.items ∧
    canonicalSourceA.statedValue ≠ fabricatedClaim.statedValue ∧
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        fabricatedClaim (linkToA 2) = false := by
  decide

/-- Hollow audit (Test D): flipping the claim value or the linked
document flips backed status; it is computed, not supplied. -/
theorem graph_not_supplied_hollow :
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToA 1) ≠
      linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        { canonicalClaim with statedValue := 6 } (linkToA 1) ∧
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToA 1) ≠
      linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToB 1) := by
  decide

#print axioms VerifiableAI.claimEvidenceGraph1933_canonical_check_PARTIAL
#print axioms VerifiableAI.link_existence_not_support_NEGATIVE
#print axioms VerifiableAI.witness_1933

end VerifiableAI
