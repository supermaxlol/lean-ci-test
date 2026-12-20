/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HolderProofOfPossession1897

/-!
# Selective disclosure (Stage 1898, Wave III)

Plan: reveal only explicitly permitted credential attributes.
Disclosure is a projection of the Stage 1897 canonical credential
by an explicit permitted-attribute list; anything not permitted,
in particular government id, address and birth date, is absent
from the disclosed view by construction and by theorem.

Overlap audit (exact): Phase B Stage 1824
`ContextualDataProjection1824.project`/`allowedFields` projects
institutional actor data by purpose and Stage 1827
`InstitutionalDataBoundary1827.CanAccess` governs cross-purpose
access; neither projects credential attributes under a holder
presentation, so this is a distinct object, bridged to the gate
only in Wave IV. Waves I-II are imported at Stage 1897 (both capstones) and bridged there and at 1901/1902/1903, composed at 1904; this stage inherits those bridges through the chain.
Superseded index draft `ThresholdEligibility1898`: 0 keep as-is.

**Status: PARTIAL (conditional crypto).** The projection is
proved; that a real presentation cryptographically hides the
undisclosed attributes is conditional on the proof system.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- Disclose exactly the permitted attributes, in credential
order. -/
def disclose : List Attr → List (Attr × Nat) → List (Attr × Nat)
  | _, [] => []
  | permitted, (a, v) :: rest =>
      if a ∈ permitted then (a, v) :: disclose permitted rest
      else disclose permitted rest

/-- Every disclosed attribute is explicitly permitted. -/
theorem disclose_subset_permitted (permitted : List Attr)
    (attrs : List (Attr × Nat)) (a : Attr) (v : Nat)
    (h : (a, v) ∈ disclose permitted attrs) : a ∈ permitted := by
  induction attrs with
  | nil => simp [disclose] at h
  | cons head rest ih =>
      obtain ⟨a', v'⟩ := head
      unfold disclose at h
      split at h
      · cases h with
        | head => assumption
        | tail _ htail => exact ih htail
      · exact ih h

/-- An attribute that is not permitted is never disclosed, at
any value. -/
theorem disclose_excludes_unpermitted (permitted : List Attr)
    (attrs : List (Attr × Nat)) (a : Attr) (v : Nat)
    (h : a ∉ permitted) : (a, v) ∉ disclose permitted attrs := by
  intro hmem
  exact h (disclose_subset_permitted permitted attrs a v hmem)

theorem witness_1898 :
    disclose [Attr.age] witnessCred.attrs = [(Attr.age, 20)] ∧
      disclose [] witnessCred.attrs = [] := by
  decide

/-- The demonstration attributes stay hidden: with only age
permitted, no government id, address or birth date value can
appear in the disclosure. -/
theorem disclosure_hides_identity_attributes (v : Nat) :
    (Attr.govId, v) ∉ disclose [Attr.age] witnessCred.attrs ∧
      (Attr.address, v) ∉ disclose [Attr.age] witnessCred.attrs ∧
      (Attr.birthDate, v) ∉ disclose [Attr.age]
        witnessCred.attrs :=
  ⟨disclose_excludes_unpermitted _ _ _ _ (by decide),
    disclose_excludes_unpermitted _ _ _ _ (by decide),
    disclose_excludes_unpermitted _ _ _ _ (by decide)⟩

/-- NEGATIVE: permission is load-bearing. Permit the government
id and it is disclosed; the protection comes from the permitted
list, not from the credential, so a request that demands extra
attributes is exactly where Wave IV minimum-disclosure policy
must bite. -/
theorem disclosure_permission_drop_NEGATIVE :
    disclose [Attr.age, Attr.govId] witnessCred.attrs
      = [(Attr.age, 20), (Attr.govId, 999111)] := by
  decide

/-- Privacy test: two credentials differing only in hidden
attributes produce the identical disclosure, so the view does
not determine the hidden values. -/
theorem disclosure_privacy_view_not_determining :
    disclose [Attr.age] witnessCred.attrs
      = disclose [Attr.age]
          { witnessCred with
            attrs := [(Attr.age, 20), (Attr.income, 9000),
              (Attr.govId, 111999), (Attr.address, 222555),
              (Attr.birthDate, 19991231)] }.attrs ∧
      lookupAttr witnessCred.attrs Attr.govId
        ≠ lookupAttr [(Attr.age, 20), (Attr.govId, 111999)]
            Attr.govId := by
  decide

/-- Hollow audit: the disclosure is computed from the permitted
list, not supplied; the same credential discloses differently
under different permissions. -/
theorem disclosure_not_supplied_hollow :
    disclose [] witnessCred.attrs
      ≠ disclose [Attr.age] witnessCred.attrs := by
  decide

/-- Headline, PARTIAL conditional crypto: disclosed attributes
are exactly a subset of the permitted list, identity attributes
are excluded when unpermitted, and hidden values are not
determined by the view. -/
theorem selectiveDisclosure1898_PARTIAL :
    (∀ permitted attrs a v,
      (a, v) ∈ disclose permitted attrs → a ∈ permitted) ∧
    disclose [Attr.age] witnessCred.attrs = [(Attr.age, 20)] ∧
    (∀ v, (Attr.govId, v) ∉ disclose [Attr.age]
      witnessCred.attrs) :=
  ⟨disclose_subset_permitted, witness_1898.1,
    fun v => (disclosure_hides_identity_attributes v).1⟩

#print axioms PrivateEligibility.selectiveDisclosure1898_PARTIAL
#print axioms PrivateEligibility.disclosure_permission_drop_NEGATIVE
#print axioms PrivateEligibility.witness_1898

end PrivateEligibility
