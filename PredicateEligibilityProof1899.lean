/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import SelectiveDisclosure1898

/-!
# Predicate eligibility proof (Stage 1899, Wave III)

Plan: prove a Boolean condition over private attributes. The
verifier view carries the attribute kind, the threshold and one
Boolean result, never the attribute value. In-model completeness
and soundness are exact: the view accepts iff the private
attribute meets the threshold. That a real zero-knowledge proof
hides the witness beyond this view is conditional on the proof
system and on the Stage 1897 tag interface, whose assumptions are
registered at Stage 1896 (assumed/open, discharging nothing; bridged
at Stage 1902). Waves I-II enter through the Stage 1897 capstone
imports.

Overlap audit (exact): Phase B Stage 1825
`RuleVersionedThresholds1825.ThresholdCriteria` classifies a
supplied value under a rule version; it does not prove a
predicate over a private credential attribute, so no duplication.
Superseded index draft `LiveEligibility1899`: 0 keep as-is.

**Status: PARTIAL (conditional crypto).** Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- A threshold predicate over one private attribute. -/
structure Predicate where
  attr : Attr
  threshold : Nat
  deriving DecidableEq, Repr

/-- The predicate holds of the credential's private attribute. -/
def predicateHolds (cred : Credential) (p : Predicate) : Prop :=
  p.threshold ≤ lookupAttr cred.attrs p.attr

/-- Everything the verifier is permitted to see: which attribute
kind, which threshold, and the Boolean outcome. No value field
exists. -/
structure PredicateProofView where
  attr : Attr
  threshold : Nat
  result : Bool
  deriving DecidableEq, Repr

/-- Honest prover view, computed from the private attribute. -/
def predicateView (cred : Credential) (p : Predicate) :
    PredicateProofView where
  attr := p.attr
  threshold := p.threshold
  result := decide (p.threshold ≤ lookupAttr cred.attrs p.attr)

/-- Completeness and soundness in-model, as one exact
equivalence: acceptance is neither weaker nor stronger than the
predicate over the private attribute. -/
theorem predicateView_result_iff (cred : Credential)
    (p : Predicate) :
    (predicateView cred p).result = true ↔
      predicateHolds cred p := by
  unfold predicateView predicateHolds
  simp

theorem witness_1899 :
    predicateView witnessCred ⟨Attr.age, 18⟩
      = ⟨Attr.age, 18, true⟩ := by
  decide

/-- NEGATIVE: drop the satisfying attribute and the same
predicate rejects; an under-age credential cannot produce an
accepting view for age at least 18. -/
theorem predicate_drop_NEGATIVE :
    predicateView
        { witnessCred with
          attrs := [(Attr.age, 17), (Attr.govId, 999111)] }
        ⟨Attr.age, 18⟩ = ⟨Attr.age, 18, false⟩ ∧
      ¬ predicateHolds
        { witnessCred with attrs := [(Attr.age, 17)] }
        ⟨Attr.age, 18⟩ :=
  ⟨by decide, by unfold predicateHolds lookupAttr; decide⟩

/-- Privacy test: ages 20 and 35 give the identical verifier
view for age at least 18, so the view does not determine the
exact age. Independent predicates stay independent: the age view
says nothing about income, whose view is a separate object. -/
theorem predicate_privacy_view_not_determining :
    predicateView witnessCred ⟨Attr.age, 18⟩
      = predicateView
          { witnessCred with
            attrs := [(Attr.age, 35), (Attr.income, 1),
              (Attr.govId, 111999), (Attr.address, 222555),
              (Attr.birthDate, 19900101)] }
          ⟨Attr.age, 18⟩ ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 := by
  decide

/-- Hollow audit: the Boolean is computed, not supplied; the
same credential flips outcome when only the threshold changes. -/
theorem predicate_not_supplied_hollow :
    (predicateView witnessCred ⟨Attr.age, 18⟩).result = true ∧
      (predicateView witnessCred ⟨Attr.age, 21⟩).result
        = false := by
  decide

/-- Headline, PARTIAL conditional crypto: exact in-model
completeness/soundness for the Boolean predicate, with a view
that does not determine the private value. -/
theorem predicateEligibilityProof1899_PARTIAL :
    (∀ cred p, (predicateView cred p).result = true ↔
      predicateHolds cred p) ∧
    predicateView witnessCred ⟨Attr.age, 18⟩
      = ⟨Attr.age, 18, true⟩ ∧
    (predicateView
      { witnessCred with attrs := [(Attr.age, 17)] }
      ⟨Attr.age, 18⟩).result = false :=
  ⟨predicateView_result_iff, witness_1899,
    by decide⟩

#print axioms PrivateEligibility.predicateEligibilityProof1899_PARTIAL
#print axioms PrivateEligibility.predicate_drop_NEGATIVE
#print axioms PrivateEligibility.witness_1899

end PrivateEligibility
