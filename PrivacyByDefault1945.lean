/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivacyPreservingGateCapstone1912
import CrossInstitutionalPrivacyCapstone1920
import IndependentVerification1847
import ContestabilityAccessPreservation1863

/-!
# Privacy by default (Stage 1945, Wave IX)

Plan: establish minimal disclosure as the default. The default
form of any proof request demands no exact disclosure at all:
defaulting strips every requested attribute, and a lawfully
shaped request so defaulted always satisfies Stage 1907 minimum
disclosure. Disclosure is therefore opt-in against a proved
necessity, never the starting position. Constitutional
principle: an institution may verify the condition necessary
for a legitimate decision; it does not thereby acquire an
unlimited right to know, retain or reuse the private
information behind that condition.

Overlap audit (exact): composes Stage 1907
`minimumDisclosureAccepted` / `necessaryAttrs` /
`unnecessary_disclosure_NEGATIVE`, Stage 1905
`canonicalProofRequest` / `lawfulRequestShape`, Stage 1912
`witness_1912`. 1907 rejects over-asking; it does not define
the default request form. This stage does. Wave V 1913-1920 is
imported here through its capstone
`CrossInstitutionalPrivacyCapstone1920`, so the pairwise
identifier, domain-separation, nullifier, collusion and metadata
legs are available to this wave: Stage 1947 bridges its
purpose-scoped identifier to Stage 1913 `pairwiseId` and Stage
1952 composes `crossInstitutionalPrivacyCapstone1920_PARTIAL`
into the constitution capstone.

**Status: PARTIAL (conditional).** Default minimal disclosure
is proved in-model; real default settings in deployed wallets
and gates, and retention defaults, are OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- The default form of a request: same gate, institution,
purpose, predicate, rule version and nonce, but no exact
disclosure demanded. -/
def defaulted (req : ProofRequest) : ProofRequest :=
  { req with requestedAttrs := [] }

/-- General theorem: defaulting any lawfully shaped request
satisfies minimum disclosure, whatever it originally demanded.
The necessary exact-disclosure set is empty (Stage 1907), so
the default is always available. -/
theorem defaulted_minimum_disclosure (req : ProofRequest)
    (h : lawfulRequestShape req = true) :
    minimumDisclosureAccepted (defaulted req) = true := by
  unfold lawfulRequestShape WellFormedProofRequest at h
  unfold minimumDisclosureAccepted defaulted lawfulRequestShape
    WellFormedProofRequest
  simp at h ⊢
  exact ⟨h.1, h.2.1⟩

/-- Witness (Test A): the canonical request is already the
default form, is accepted, and its receipt discloses nothing
(Stages 1907/1910/1912 composed). -/
theorem witness_1945 :
    defaulted canonicalProofRequest = canonicalProofRequest ∧
      minimumDisclosureAccepted canonicalProofRequest = true ∧
      canonicalReceipt.disclosed = [] ∧
      canonicalGateOutcome = GateOutcome.approved :=
  ⟨rfl, witness_1912.2.1, witness_1912.2.2.2.2.2.2.2.1,
    witness_1912.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the default). The
same request demanding the government id or the exact age is
not the default and is rejected; only defaulting restores
acceptance. Minimal disclosure is not automatic without the
default rule. -/
theorem nondefault_disclosure_NEGATIVE :
    minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = false ∧
      minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.age] } = false ∧
      minimumDisclosureAccepted
        (defaulted { canonicalProofRequest with
          requestedAttrs := [Attr.govId] }) = true :=
  ⟨unnecessary_disclosure_NEGATIVE.2.2.2.1,
    unnecessary_disclosure_NEGATIVE.1, by decide⟩

/-- Privacy test: the default disclosure is empty for every
credential, so no attribute value can appear in it. -/
theorem privacy_by_default_privacy (cred : PrivateEligibility.Credential) :
    disclose (defaulted canonicalProofRequest).requestedAttrs
        cred.attrs = [] := by
  show disclose [] cred.attrs = []
  induction cred.attrs with
  | nil => rfl
  | cons head rest ih =>
      obtain ⟨a, v⟩ := head
      simp [disclose, ih]

/-- Hollow audit (Test D): acceptance is computed, not a
supplied flag; adding one demanded attribute to the default
flips acceptance from true to false. -/
theorem privacy_by_default_not_supplied_hollow :
    minimumDisclosureAccepted (defaulted canonicalProofRequest)
        = true ∧
      minimumDisclosureAccepted
        { defaulted canonicalProofRequest with
          requestedAttrs := [Attr.income] } = false := by
  decide

/-- Headline, PARTIAL conditional: minimal disclosure is the
default form of every lawfully shaped request, the canonical
path already runs on it with an empty receipt disclosure, and
departing from the default is rejected. -/
theorem privacyByDefault1945_PARTIAL :
    (∀ req : ProofRequest, lawfulRequestShape req = true →
      minimumDisclosureAccepted (defaulted req) = true) ∧
      defaulted canonicalProofRequest = canonicalProofRequest ∧
      canonicalReceipt.disclosed = [] ∧
      minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = false :=
  ⟨defaulted_minimum_disclosure, witness_1945.1, witness_1945.2.2.1,
    nondefault_disclosure_NEGATIVE.1⟩

#print axioms PrivacyConstitution.privacyByDefault1945_PARTIAL
#print axioms PrivacyConstitution.nondefault_disclosure_NEGATIVE
#print axioms PrivacyConstitution.witness_1945

end PrivacyConstitution
