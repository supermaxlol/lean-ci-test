/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CitationIntegrityVsSupport1934

/-!
# Contradiction, uncertainty and abstention (Stage 1935, Wave VII)

Plan: represent conflicting sources, uncertainty and justified
refusal to conclude. Assessment over integrity-checked sources
(Stage 1934): supporting-only concludes, no supporting source
abstains, supporting plus contradicting sources refer for human
review with the contradiction count as the in-model uncertainty.
On the canonical path A (states 5) and B (states 6) both have
citation integrity, so claim 1 is referred, not concluded -- even
though the executed output and tool agree with A. Calibrated
uncertainty, source weighting and who reviews are OPEN.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

inductive Assessment where
  | conclude (value : Nat)
  | abstain
  | humanReview (contradictions : Nat)
  deriving DecidableEq, Repr

def isSupporting (claim : OutputClaim) (s : SourceItem) : Bool :=
  claimSupportedBy claim s

def isContradicting (claim : OutputClaim) (s : SourceItem) : Bool :=
  !(claimSupportedBy claim s)

def countSupporting (claim : OutputClaim) :
    List SourceItem → Nat
  | [] => 0
  | s :: ss =>
      (if isSupporting claim s then 1 else 0) +
        countSupporting claim ss

def countContradicting (claim : OutputClaim) :
    List SourceItem → Nat
  | [] => 0
  | s :: ss =>
      (if isContradicting claim s then 1 else 0) +
        countContradicting claim ss

/-- Assessment rule: support with contradiction refers for human
review; support without contradiction concludes; no support
abstains (contradiction alone is not a claim to review). -/
def assess (claim : OutputClaim) (sources : List SourceItem) :
    Assessment :=
  if countSupporting claim sources > 0 &&
      countContradicting claim sources > 0 then
    Assessment.humanReview (countContradicting claim sources)
  else if countSupporting claim sources > 0 then
    Assessment.conclude claim.statedValue
  else
    Assessment.abstain

/-- Headline (PARTIAL as a stage): canonical A+B refer claim 1 for
human review with one contradiction; A alone concludes 5; B alone
and the empty source list abstain for claim 1. -/
theorem contradictionUncertaintyAndAbstention1935_canonical_check_PARTIAL :
    assess canonicalClaim [canonicalSourceA, canonicalSourceB] =
      Assessment.humanReview 1 ∧
    assess canonicalClaim [canonicalSourceA] =
      Assessment.conclude 5 ∧
    assess canonicalClaim [canonicalSourceB] = Assessment.abstain ∧
    assess canonicalClaim [] = Assessment.abstain ∧
    countSupporting canonicalClaim
        [canonicalSourceA, canonicalSourceB] = 1 ∧
    countContradicting canonicalClaim
        [canonicalSourceA, canonicalSourceB] = 1 := by
  decide

/-- Witness (Test A): both contradicting sources have citation
integrity (Stage 1934 composed), so the referral is justified
refusal under genuine conflict, not missing evidence. -/
theorem witness_1935 :
    citationIntegrity canonicalSnapshot canonicalTrace
        canonicalSourceA = true ∧
    citationIntegrity canonicalSnapshot canonicalTrace
        canonicalSourceB = true ∧
    assess canonicalClaim [canonicalSourceA, canonicalSourceB] =
      Assessment.humanReview 1 := by
  decide

/-- NEGATIVE (Test B, contradiction leg dropped): a first-source
rule concludes 5 from A alone in the list head and never sees B;
the full assessment on the same sources refers instead. Dropping
the contradiction leg manufactures certainty the evidence does not
support -- and here the concluded 5 is not even the correct
answer. -/
def firstSourceAssess (claim : OutputClaim) :
    List SourceItem → Assessment
  | [] => Assessment.abstain
  | s :: _ =>
      if isSupporting claim s then
        Assessment.conclude claim.statedValue
      else
        Assessment.abstain

theorem contradiction_leg_drop_NEGATIVE :
    firstSourceAssess canonicalClaim
        [canonicalSourceA, canonicalSourceB] =
      Assessment.conclude 5 ∧
    assess canonicalClaim [canonicalSourceA, canonicalSourceB] ≠
      Assessment.conclude 5 ∧
    canonicalClaim.statedValue ≠ correctAnswer1928 := by
  decide

/-- Hollow audit (Test D): removing B flips referral to conclusion
and removing A flips it to abstention; assessment is computed from
the sources, not supplied. -/
theorem assessment_not_supplied_hollow :
    assess canonicalClaim [canonicalSourceA, canonicalSourceB] ≠
      assess canonicalClaim [canonicalSourceA] ∧
    assess canonicalClaim [canonicalSourceA, canonicalSourceB] ≠
      assess canonicalClaim [canonicalSourceB] := by
  decide

#print axioms VerifiableAI.contradictionUncertaintyAndAbstention1935_canonical_check_PARTIAL
#print axioms VerifiableAI.contradiction_leg_drop_NEGATIVE
#print axioms VerifiableAI.witness_1935

end VerifiableAI
