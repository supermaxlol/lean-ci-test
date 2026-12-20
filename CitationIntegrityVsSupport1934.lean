/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ClaimEvidenceGraph1933

/-!
# Citation integrity vs support (Stage 1934, Wave VII)

Plan: separate proof that a citation exists from evidence that it
supports a claim -- the plan's critical decomposition. Citation
integrity: the cited source is in the committed snapshot, was
retrieved, and its provenance opening verifies with authentication
(Stages 1929-1931). Claim support, in-model: the cited source's
stated value equals the claim's value. The two are independent:
source B is a citation with full integrity for claim 1 yet does not
support it (B states 6); the unauthenticated copy of A matches the
claim value yet lacks integrity. Real semantic support (entailment,
context, domain rules, human review) and source factual correctness
are OPEN and not established by either leg.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

/-- Citation integrity: snapshot membership, retrieval presence and
recorded authenticated provenance. Says nothing about support. -/
def citationIntegrity (snap : CorpusSnapshot) (t : RetrievalTrace)
    (s : SourceItem) : Bool :=
  snap.items.contains s &&
    t.retrieved.contains (pairOfSource s) &&
    provenanceRecorded s

/-- In-model claim support: stated values agree. Says nothing
about integrity, semantics beyond value, or truth. -/
def claimSupportedBy (claim : OutputClaim) (s : SourceItem) :
    Bool :=
  s.statedValue == claim.statedValue

/-- Headline (PARTIAL as a stage): the decomposition on the
canonical path. A has integrity and supports claim 1; B has
integrity and does not support claim 1; the unauthenticated copy
of A matches the value but has no integrity; the fabricated source
has neither. -/
theorem citationIntegrityVsSupport1934_canonical_check_PARTIAL :
    citationIntegrity canonicalSnapshot canonicalTrace
        canonicalSourceA = true ∧
    claimSupportedBy canonicalClaim canonicalSourceA = true ∧
    citationIntegrity canonicalSnapshot canonicalTrace
        canonicalSourceB = true ∧
    claimSupportedBy canonicalClaim canonicalSourceB = false ∧
    citationIntegrity canonicalSnapshot canonicalTrace
        unauthenticatedSourceA = false ∧
    claimSupportedBy canonicalClaim unauthenticatedSourceA = true ∧
    citationIntegrity canonicalSnapshot canonicalTrace
        fabricatedSource = false := by
  decide

/-- Witness (Test A): integrity plus support for A composes with
the Stage 1933 backed link for the same claim and passage. -/
theorem witness_1934 :
    citationIntegrity canonicalSnapshot canonicalTrace
        canonicalSourceA = true ∧
    claimSupportedBy canonicalClaim canonicalSourceA = true ∧
    linkBacked canonicalSnapshot canonicalTrace canonicalGraph
        canonicalClaim (linkToA 1) = true := by
  decide

/-- NEGATIVE (Test B, support leg dropped): the general claim
"citation integrity implies claim support" is false in this very
model -- source B is the counterexample. Likewise value agreement
without integrity (unauthenticated copy) is not a verified
citation. Cryptographic integrity does not establish support, and
support-in-model does not establish factual truth (claim 1's value
5 is still not the correct answer 6). -/
theorem integrity_not_support_NEGATIVE :
    ¬ (∀ (claim : OutputClaim) (s : SourceItem),
        citationIntegrity canonicalSnapshot canonicalTrace s = true →
        claimSupportedBy claim s = true) ∧
    canonicalClaim.statedValue ≠ correctAnswer1928 := by
  constructor
  · intro h
    have hB := h canonicalClaim canonicalSourceB (by decide)
    exact absurd hB (by decide)
  · decide

/-- Hollow audit (Test D): flipping B's stated value to 5 would
flip support while integrity is unchanged in kind; the two legs
move independently, neither is a supplied verdict. -/
theorem integrity_support_not_supplied_hollow :
    claimSupportedBy canonicalClaim canonicalSourceB ≠
      claimSupportedBy canonicalClaim
        { canonicalSourceB with statedValue := 5 } ∧
    citationIntegrity canonicalSnapshot canonicalTrace
        canonicalSourceA ≠
      citationIntegrity canonicalSnapshot canonicalTrace
        unauthenticatedSourceA := by
  decide

#print axioms VerifiableAI.citationIntegrityVsSupport1934_canonical_check_PARTIAL
#print axioms VerifiableAI.integrity_not_support_NEGATIVE
#print axioms VerifiableAI.witness_1934

end VerifiableAI
