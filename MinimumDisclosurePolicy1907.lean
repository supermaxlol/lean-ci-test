/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PurposeBoundProofRequest1906

/-!
# Minimum disclosure policy (Stage 1907, Wave IV)

Plan: reject requests for information unnecessary to the stated
decision. Where a predicate proof over a private attribute
decides the condition (Stages 1899-1900), exact disclosure of
that attribute is unnecessary by construction: the necessary
exact-disclosure set for a predicate-decided gate is empty, for
every purpose. A request demanding the exact age, the exact
income or any identity attribute is therefore rejected as a
request, before any proof is presented; the applicant is not
denied for the institution's over-asking (Stage 1909 refers
such requests). This is the plan's failure mode 2, unauthorised
institutional demands, made a checkable policy.

Overlap audit (exact): composes Stage 1905
`WellFormedProofRequest` / `lawfulRequestShape`, Stage 1898
`disclose` / `disclose_excludes_unpermitted` /
`disclosure_permission_drop_NEGATIVE`, Stage 1899
`predicateView`, Stage 1824 `allowedFields` and Stage 1827
`data_boundary_no_cross_purpose`. 1824 projects data already
held to a purpose; 1898 discloses what is permitted. Neither
rejects an over-asking request. This stage does. No superseded
index draft kept.

**Status: PARTIAL (conditional).** Necessity is proved relative
to the predicate-proof model; which real decisions genuinely
need exact values, and coercive-demand remedies, are Wave IX.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- Exact disclosures necessary to a predicate-decided gate:
none, for every purpose. The predicate proof decides the
condition; the exact value behind it is unnecessary. -/
def necessaryAttrs (_purpose : Purpose) : List Attr := []

/-- Boolean necessity check for one demanded attribute. -/
def necessaryCheck (purpose : Purpose) (a : Attr) : Bool :=
  a ∈ necessaryAttrs purpose

/-- A request satisfies minimum disclosure when it is well-formed
in shape and every exact disclosure it demands is necessary.
Since the necessary set is empty, any demanded exact disclosure
fails. -/
def minimumDisclosureAccepted (req : ProofRequest) : Bool :=
  lawfulRequestShape req &&
    req.requestedAttrs.all (necessaryCheck req.purpose)

/-- Witness (Test A): the canonical request, demanding no exact
disclosure, is accepted by the policy; the disclosure it
produces is empty; and health data is outside the lending
projection on the data side (Stages 1824/1827). -/
theorem witness_1907 :
    minimumDisclosureAccepted canonicalProofRequest = true ∧
      disclose canonicalProofRequest.requestedAttrs
          witnessCred.attrs = [] ∧
      DataField.health ∉ allowedFields Purpose.lending ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨by decide, by decide, by decide,
    data_boundary_no_cross_purpose.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: necessity). The same
request demanding the exact age, the exact income, the
qualification, or the government id is rejected in each case,
although the predicate proof would decide the condition
without any of them. Over-asking is rejected as a request. -/
theorem unnecessary_disclosure_NEGATIVE :
    minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.age] } = false ∧
      minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.income] } = false ∧
      minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.qualification] } = false ∧
      minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = false ∧
      (predicateView witnessCred
        canonicalProofRequest.predicate).result = true := by
  decide

/-- No government id value appears in the empty disclosure. -/
theorem govId_not_in_empty_disclosure (v : Nat) :
    (Attr.govId, v) ∉
      disclose canonicalProofRequest.requestedAttrs
        witnessCred.attrs :=
  disclose_excludes_unpermitted _ _ _ _ (by decide)

/-- Privacy test: exact disclosure would reveal what the
predicate proof hides. Disclosing age reveals 20 exactly
(Stage 1898), while the predicate view is identical for ages
20 and 35; and no identity attribute can appear in the empty
disclosure the policy accepts, at any value. -/
theorem minimum_disclosure_privacy :
    disclose [Attr.age] witnessCred.attrs = [(Attr.age, 20)] ∧
      predicateView witnessCred ⟨Attr.age, 18⟩
        = predicateView
            { witnessCred with attrs := [(Attr.age, 35)] }
            ⟨Attr.age, 18⟩ ∧
      (∀ v : Nat, (Attr.govId, v) ∉
        disclose canonicalProofRequest.requestedAttrs
          witnessCred.attrs) ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 :=
  ⟨witness_1898.1, by decide, govId_not_in_empty_disclosure,
    by decide⟩

/-- Hollow audit (Test D): policy acceptance is computed from
the demanded disclosures, not supplied; adding one unnecessary
attribute to the same request flips it, and permitting the
government id really would disclose it (Stage 1898), so the
rejection is load-bearing. -/
theorem minimum_disclosure_not_supplied_hollow :
    minimumDisclosureAccepted canonicalProofRequest = true ∧
      minimumDisclosureAccepted
          { canonicalProofRequest with
            requestedAttrs := [Attr.age] } = false ∧
      disclose [Attr.age, Attr.govId] witnessCred.attrs
        = [(Attr.age, 20), (Attr.govId, 999111)] :=
  ⟨by decide, unnecessary_disclosure_NEGATIVE.1,
    disclosure_permission_drop_NEGATIVE⟩

/-- Headline, PARTIAL conditional: minimum disclosure accepts
the predicate-only canonical request with empty disclosure and
rejects every exact-disclosure demand as unnecessary to the
stated decision. -/
theorem minimumDisclosurePolicy1907_canonical_check_PARTIAL :
    minimumDisclosureAccepted canonicalProofRequest = true ∧
      minimumDisclosureAccepted
          { canonicalProofRequest with
            requestedAttrs := [Attr.age] } = false ∧
      minimumDisclosureAccepted
          { canonicalProofRequest with
            requestedAttrs := [Attr.govId] } = false ∧
      disclose canonicalProofRequest.requestedAttrs
          witnessCred.attrs = [] :=
  ⟨witness_1907.1, unnecessary_disclosure_NEGATIVE.1,
    unnecessary_disclosure_NEGATIVE.2.2.2.1, witness_1907.2.1⟩

#print axioms PrivacyGate.minimumDisclosurePolicy1907_canonical_check_PARTIAL
#print axioms PrivacyGate.unnecessary_disclosure_NEGATIVE
#print axioms PrivacyGate.witness_1907

end PrivacyGate
