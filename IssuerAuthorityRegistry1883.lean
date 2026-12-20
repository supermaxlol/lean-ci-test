/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CredentialSchemaVersioning1882

/-!
# Issuer authority registry: identities, scopes, delegation (1883)

Plan objective (Wave I): define issuer identities, authority scopes
and delegated permissions. Authority is a registry relation between
an institution, an evidence scope (Stage 1814 `EvidenceScope`,
reused as the claim class) and a time window -- never a property of
an institution alone. The registry may attest ownership; the bank
may attest financing capacity; neither authority leaks into the
other's scope (plan negative: authority over one claim type must not
grant authority over unrelated claims). Delegation is bounded: the
local registrar's delegated ownership authority sits inside the
registry's own scope and window, and expires before it.

Composition (exact): Stage 1882 schema scope; Stage 1845
`canonicalMatrix`/`Controls` composed as a distinct relation --
holding the recognition power is not issuer authority, and the
registry holds no verification power. Salvage: old
`batch1877-1884/Credential1881` grant-based authority and
`batch1885-1892/*` audited, 0 keep as-is (their `Grant` ontology is
the superseded 1845 draft's, dropped there as a one-row matrix).

**Status: PARTIAL** (in-model legs proved; PROVED-CONDITIONAL on the
supplied registry). Who may write the registry, and whether its
assignments are legitimate, are OPEN (Phases E/I). Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- One registry entry: an issuer identity, the scopes it may attest,
its authority window, and the institution that delegated it, if any. -/
structure IssuerEntry where
  issuer : Institution
  scopes : List EvidenceScope
  validFrom : Time
  validUntil : Time
  delegatedBy : Option Institution
  deriving DecidableEq, Repr

/-- The issuer authority registry: an explicit list, so authority
claims are decidable and auditable entry by entry. -/
structure IssuerRegistry where
  entries : List IssuerEntry
  deriving DecidableEq, Repr

/-- Delegated sub-issuer on the common path, distinct from the five
canonical holders of Stage 1845. -/
def localRegistrar : Institution := ⟨6⟩

/-- Canonical registry: registry attests ownership, bank attests
financing capacity, local registrar holds delegated ownership
authority for a shorter window. The verifier institution is absent:
verifying evidence (Stage 1847) is not issuing credentials. -/
def canonicalIssuerRegistry : IssuerRegistry where
  entries :=
    [⟨registry, [EvidenceScope.ownership], 0, 100, none⟩,
     ⟨bank, [EvidenceScope.financingCapacity], 0, 100, none⟩,
     ⟨localRegistrar, [EvidenceScope.ownership], 0, 20, some registry⟩]

/-- Authorised issuer: some registry entry names this issuer, covers
this scope, and its window contains the time. All three legs named. -/
def AuthorisedIssuer (reg : IssuerRegistry) (i : Institution)
    (scope : EvidenceScope) (t : Time) : Prop :=
  ∃ e ∈ reg.entries, e.issuer = i ∧ scope ∈ e.scopes ∧
    e.validFrom ≤ t ∧ t ≤ e.validUntil

instance (reg : IssuerRegistry) (i : Institution)
    (scope : EvidenceScope) (t : Time) :
    Decidable (AuthorisedIssuer reg i scope t) :=
  inferInstanceAs (Decidable (∃ e ∈ reg.entries, e.issuer = i ∧
    scope ∈ e.scopes ∧ e.validFrom ≤ t ∧ t ≤ e.validUntil))

/-- Delegation soundness: every delegated entry's scopes are covered
by its delegator's entry, inside the delegator's window. Delegation
cannot widen scope or extend time. -/
def DelegationSound (reg : IssuerRegistry) : Prop :=
  ∀ e ∈ reg.entries, ∀ scope ∈ e.scopes, ∀ d : Institution,
    e.delegatedBy = some d →
      ∃ de ∈ reg.entries, de.issuer = d ∧ scope ∈ de.scopes ∧
        de.validFrom ≤ e.validFrom ∧ e.validUntil ≤ de.validUntil

/-- Headline (PARTIAL as a stage, proved in-model): the registry is
authorised for ownership at time 10, the bank is not, the bank is
authorised for financing capacity, the delegated registrar is
authorised inside its window and not after it, and delegation in
the canonical registry is sound. -/
theorem issuerAuthorityRegistry1883_PARTIAL :
    AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.ownership 10 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.ownership 10 ∧
      AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.financingCapacity 10 ∧
      AuthorisedIssuer canonicalIssuerRegistry localRegistrar
        EvidenceScope.ownership 10 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry localRegistrar
        EvidenceScope.ownership 30 ∧
      DelegationSound canonicalIssuerRegistry := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro e he scope hscope d hd
  simp [canonicalIssuerRegistry] at he
  rcases he with rfl | rfl | rfl
  · simp at hd
  · simp at hd
  · simp at hd
    subst hd
    simp at hscope
    subst hscope
    exact ⟨⟨registry, [EvidenceScope.ownership], 0, 100, none⟩,
      by simp [canonicalIssuerRegistry], rfl, by simp, by decide,
      by decide⟩

/-- Witness (Test A): issuer authority composed with the Stage 1845
power matrix on the same institutions: the registry controls
recognition and is the authorised ownership issuer, holds no
verification power, and the verifier holds verification while being
authorised to issue nothing in this registry. Two relations, one
path, not identified. -/
theorem witness_1883 :
    AuthorisedIssuer canonicalIssuerRegistry registry
        canonicalSchema.requiredScope 10 ∧
      Controls canonicalMatrix registry Power.recognition ∧
      ¬ Controls canonicalMatrix registry Power.verification ∧
      Controls canonicalMatrix verifierInst Power.verification ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry verifierInst
        EvidenceScope.ownership 10 :=
  ⟨issuerAuthorityRegistry1883_PARTIAL.1, witness_1845.1,
    canonical_matrix_coverage.2.2.2.2.2.2.2.2.1,
    canonical_matrix_coverage.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide⟩

/-- Authority with the scope leg dropped: authorised for something,
at some scope, in window. -/
def AuthorisedAnyScope (reg : IssuerRegistry) (i : Institution)
    (t : Time) : Prop :=
  ∃ scope : EvidenceScope, AuthorisedIssuer reg i scope t

/-- NEGATIVE (Test B, dropped hypothesis: scope; plan negative,
authority scope leak). Drop the scope leg and the bank -- authorised
for financing capacity -- passes as an ownership issuer. With the
scope leg, it does not. Authority over one claim type grants
nothing over unrelated claims. -/
theorem authority_scope_leak_NEGATIVE :
    AuthorisedAnyScope canonicalIssuerRegistry bank 10 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.ownership 10 ∧
      AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.financingCapacity 10 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.financingCapacity 10 :=
  ⟨⟨EvidenceScope.financingCapacity,
      issuerAuthorityRegistry1883_PARTIAL.2.2.1⟩,
    issuerAuthorityRegistry1883_PARTIAL.2.1,
    issuerAuthorityRegistry1883_PARTIAL.2.2.1, by decide⟩

/-- Hollow audit (Test D): the same institution is authorised and
unauthorised depending on scope and time, and the delegated
registrar's authority ends while its delegator's continues.
Authority is a registry relation, not an identity field. -/
theorem authority_not_identity_hollow :
    AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.ownership 10 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.health 10 ∧
      AuthorisedIssuer canonicalIssuerRegistry localRegistrar
        EvidenceScope.ownership 20 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry localRegistrar
        EvidenceScope.ownership 21 ∧
      AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.ownership 21 :=
  ⟨issuerAuthorityRegistry1883_PARTIAL.1, by decide, by decide,
    by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.issuerAuthorityRegistry1883_PARTIAL
#print axioms InstitutionalAccessControl.witness_1883
#print axioms InstitutionalAccessControl.authority_scope_leak_NEGATIVE
#print axioms InstitutionalAccessControl.authority_not_identity_hollow
