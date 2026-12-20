/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ModularGateComposition1828
import CredentialFoundationCapstone1888

/-!
# Public/private statement split (Stage 1889, Wave II)

Plan objective (Wave II, governing plan 1881-1960): separate public
statements from private witnesses. The verifier receives the public
statement (claim, verifier, purpose, rule version, predicate threshold,
nonce, as-of time); the holder retains the private witness (holder,
evidence record, exact quantity, secret randomness). The public view is
the statement alone, so two witnesses for one statement give the same
public view; a leaky view that also exposes the quantity does not.

Composition (exact): imports `ModularGateComposition1828` (Phase B
capstone over Phase A) and `CredentialFoundationCapstone1888` (Wave I
capstone, which transitively reaches the same Phase A/B objects);
applies `witness_1828`, `data_boundary_no_cross_purpose`,
`canonical_claim_grounded`, and composes
`credentialFoundationCapstone1888_PARTIAL` in the Wave II to Wave I
bridge below: `PublicStatement`/`canonicalStatement` are bridged to
Wave I `VerifiableClaim`/`canonicalVerifiableClaim` via Stage 1881
`MatchesPhaseAClaim`. Bridge, not identification: preserved are
subject, quantity, predicate and claim kind, plus the threshold leg;
lost on the statement side are claim id and asserted-at time, and lost
on the claim side are verifier, purpose, rule version, nonce and
as-of time. The Phase A `Claim` leg remains, now joined to Wave I.

Also here: the finite probability space used by Stages 1890-1896. A
randomised algorithm's coins are an explicit finite list; the event
probability is the counted fraction, never a supplied number.

**Status: PARTIAL.** Interface and counting legs PROVED in-model;
concrete cryptographic instantiation OPEN. No hollow security
predicate is defined anywhere in Wave II. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- Probability of a Boolean event over an explicit finite coin list:
the counted fraction of coins on which the event holds. -/
def probEvent {Coin : Type} (coins : List Coin) (event : Coin → Bool) :
    Rat :=
  ((coins.filter event).length : Rat) / (coins.length : Rat)

theorem probEvent_nonneg {Coin : Type} (coins : List Coin)
    (event : Coin → Bool) : 0 ≤ probEvent coins event := by
  unfold probEvent
  positivity

theorem probEvent_le_one {Coin : Type} (coins : List Coin)
    (event : Coin → Bool) (_hne : coins ≠ []) :
    probEvent coins event ≤ 1 := by
  unfold probEvent
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast List.length_filter_le event coins

theorem probEvent_eq_one_of_all {Coin : Type} (coins : List Coin)
    (event : Coin → Bool) (hne : coins ≠ [])
    (hall : ∀ c ∈ coins, event c = true) :
    probEvent coins event = 1 := by
  unfold probEvent
  rw [List.filter_eq_self.mpr hall]
  exact div_self (by exact_mod_cast List.length_pos_of_ne_nil hne |>.ne')

theorem probEvent_eq_zero_of_none {Coin : Type} (coins : List Coin)
    (event : Coin → Bool) (hnone : ∀ c ∈ coins, event c = false) :
    probEvent coins event = 0 := by
  unfold probEvent
  rw [List.filter_eq_nil_iff.mpr]
  · simp
  · intro c hc
    rw [hnone c hc]
    simp

theorem exists_of_probEvent_pos {Coin : Type} (coins : List Coin)
    (event : Coin → Bool) (h : 0 < probEvent coins event) :
    ∃ c ∈ coins, event c = true := by
  by_contra hcon
  push Not at hcon
  have hnone : ∀ c ∈ coins, event c = false := by
    intro c hc
    cases he : event c with
    | false => rfl
    | true => exact absurd he (hcon c hc)
  rw [probEvent_eq_zero_of_none coins event hnone] at h
  exact lt_irrefl 0 h

theorem length_filter_or_le {Coin : Type} (coins : List Coin)
    (a b : Coin → Bool) :
    (coins.filter (fun c => a c || b c)).length ≤
      (coins.filter a).length + (coins.filter b).length := by
  induction coins with
  | nil => simp
  | cons c rest ih =>
    by_cases ha : a c = true <;> by_cases hb : b c = true <;>
      simp [ha, hb] <;> omega

/-- Union bound over the explicit coin list (used in Stage 1895). -/
theorem probEvent_or_le {Coin : Type} (coins : List Coin)
    (a b : Coin → Bool) :
    probEvent coins (fun c => a c || b c) ≤
      probEvent coins a + probEvent coins b := by
  unfold probEvent
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast length_filter_or_le coins a b

/-- The public statement: everything the verifier is entitled to see.
The predicate is `threshold ≤ private quantity`; the exact quantity
is not a field here. -/
structure PublicStatement where
  claim : Claim
  verifier : Institution
  purpose : Purpose
  ruleVersion : RuleVersion
  threshold : Nat
  nonce : Nat
  asOf : Time
  deriving DecidableEq, Repr

/-- The private witness: retained by the holder, never part of the
public view. `randomness` is the holder's secret coin material. -/
structure PrivateWitness where
  holder : Actor
  evidence : EvidenceRecord
  quantity : Nat
  randomness : Nat
  deriving DecidableEq, Repr

/-- One split instance: a public statement paired with a private
witness. The pairing itself is holder-side data. -/
structure StatementSplit where
  statement : PublicStatement
  witness : PrivateWitness
  deriving DecidableEq, Repr

/-- What the verifier sees: the statement, and nothing else. -/
def publicView (s : StatementSplit) : PublicStatement := s.statement

/-- Canonical public statement on the common path: the registry, for
ownership recognition under rule version 1, asks whether the herd
quantity is at least ten, bound to nonce 42 at time 10. -/
def canonicalStatement : PublicStatement :=
  ⟨herdClaim, registry, Purpose.ownershipRecognition, ruleV1, 10, 42, 10⟩

/-- Canonical private witness: the farmer, the canonical evidence, the
exact quantity twelve and secret randomness. -/
def canonicalWitness : PrivateWitness :=
  ⟨farmer, canonicalEvidence, 12, 7⟩

def canonicalSplit : StatementSplit :=
  ⟨canonicalStatement, canonicalWitness⟩

/-- Headline (PARTIAL as a stage, proved in-model): the public view
depends only on the statement -- replacing the witness, including its
exact quantity and randomness, does not change what the verifier sees;
and the canonical statement is over the grounded herd claim with an
authorised verifier/purpose pair (Stages 1813/1827 applied). -/
theorem publicPrivateStatementSplit1889_PARTIAL :
    (∀ (x : PublicStatement) (w₁ w₂ : PrivateWitness),
      publicView ⟨x, w₁⟩ = publicView ⟨x, w₂⟩) ∧
    canonicalStatement.claim = herdClaim ∧
    canonicalStatement.threshold ≤ canonicalWitness.quantity ∧
    CanAccess canonicalStatement.verifier DataField.herdOwnership
      canonicalStatement.purpose ∧
    ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨fun _ _ _ => rfl, rfl, by decide,
    witness_1827.1,
    data_boundary_no_cross_purpose.1⟩

/-- Witness (Test A): the canonical split, composed with the Phase B
capstone: the same farmer/herd path is approved at both gates and the
classifications stay modular (Stage 1828), while the public view of
the canonical split exposes the threshold but is unchanged if the
witness quantity were twenty instead of twelve. -/
theorem witness_1889 :
    publicView canonicalSplit = canonicalStatement ∧
    publicView ⟨canonicalStatement,
        { canonicalWitness with quantity := 20, randomness := 99 }⟩ =
      canonicalStatement ∧
    (composeDecisions recognitionGateSpec financingGateSpec herdClaim
        canonicalEvidence [] [⟨bank, herdClaim, 6⟩] 10).1.outcome =
      GateOutcome.approved ∧
    bankClassifier.classify farmerData = Classification.ineligible ∧
    employerClassifier.classify farmerData = Classification.eligible :=
  ⟨rfl, rfl, witness_1828.2.1, witness_1828.2.2.1, witness_1828.2.2.2⟩

/-- A leaky view: statement plus exact quantity. This is what the
split exists to prevent. -/
def leakyView (s : StatementSplit) : PublicStatement × Nat :=
  (s.statement, s.witness.quantity)

/-- NEGATIVE (Test B, dropped hypothesis: the split itself). If the
verifier's view includes the witness quantity, two witnesses for the
same statement become distinguishable and the exact quantity leaks:
the leaky views differ while the public views coincide. -/
theorem split_drop_NEGATIVE :
    leakyView canonicalSplit ≠
        leakyView ⟨canonicalStatement,
          { canonicalWitness with quantity := 20 }⟩ ∧
    publicView canonicalSplit =
        publicView ⟨canonicalStatement,
          { canonicalWitness with quantity := 20 }⟩ := by
  refine ⟨?_, rfl⟩
  decide

/-- Hollow audit (Test D): the threshold leg is not the quantity --
the canonical statement is satisfied by quantity twelve and by twenty,
so the public statement does not determine the private quantity; and
the nonce/rule-version legs are statement fields a replay must match
(Stage 1895), not decoration. -/
theorem split_not_quantity_hollow :
    canonicalStatement.threshold ≤ 12 ∧
    canonicalStatement.threshold ≤ 20 ∧
    canonicalStatement.nonce ≠ 43 ∧
    canonicalStatement.ruleVersion ≠ ruleV2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## Wave II to Wave I bridge (Stage 1889 rewiring)

`StatementMatchesVerifiableClaim` joins a public statement to a Wave I
verifiable claim through Stage 1881 `MatchesPhaseAClaim` (subject,
quantity, predicate and kind agree between the verifiable claim and
the statement's Phase A claim) plus the statement's threshold leg
against the verifiable claim's quantity. Preserved: subject,
quantity, predicate, kind, threshold. Lost: claim id and asserted-at
time (no statement field), and verifier, purpose, rule version, nonce
and as-of time (no verifiable-claim field). Not an identification. -/

def StatementMatchesVerifiableClaim (x : PublicStatement)
    (c : VerifiableClaim) : Prop :=
  MatchesPhaseAClaim c x.claim ∧ x.threshold ≤ c.quantity

/-- Bridge theorem: a statement whose Phase A claim is matched by a
Wave I verifiable claim, with the threshold met by that claim's
quantity, is a statement about that verifiable claim; the matched
quantity is the statement claim's quantity (Stage 1881 bridge leg
applied, not restated as a field). -/
theorem statement_verifiableClaim_bridge_1889 (x : PublicStatement)
    (c : VerifiableClaim) (h : MatchesPhaseAClaim c x.claim)
    (hthr : x.threshold ≤ c.quantity) :
    StatementMatchesVerifiableClaim x c ∧
      c.quantity = x.claim.quantity ∧
      x.threshold ≤ x.claim.quantity :=
  ⟨⟨h, hthr⟩, h.2.1, h.2.1 ▸ hthr⟩

/-- Witness (Test A) applying the bridge on the common path, composed
with `credentialFoundationCapstone1888_PARTIAL`: the canonical
statement is about the canonical verifiable claim, and that same
claim's credential is authorised-issuer issued, current at time 10
and accepted for lending under rule version 1 (Wave I authority,
validity and trust legs), while the public view still exposes only
the statement. The proof foundation is now about Wave I credentials,
not only Phase A claims. -/
theorem witness_1889_waveI_bridge :
    StatementMatchesVerifiableClaim canonicalStatement
        canonicalVerifiableClaim ∧
      AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.ownership 10 ∧
      CredentialValidAt canonicalCredential
        canonicalValidityWindow 10 ∧
      AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      publicView canonicalSplit = canonicalStatement := by
  obtain ⟨hmatch, -, -, hauth, -, -, -, -, hvalid, haccept, -, -, -⟩ :=
    credentialFoundationCapstone1888_PARTIAL
  exact ⟨(statement_verifiableClaim_bridge_1889 canonicalStatement
      canonicalVerifiableClaim hmatch (by decide)).1,
    hauth, hvalid, haccept, rfl⟩

/-- NEGATIVE (Test B, dropped hypothesis: the `MatchesPhaseAClaim`
quantity agreement). The threshold leg alone does not bridge: the
canonical threshold is met by the overstated claim's twenty head, yet
the overstated verifiable claim does not match the canonical
statement's claim, and its proposition is not true. Same model, one
named hypothesis dropped. -/
theorem statement_bridge_drop_NEGATIVE :
    canonicalStatement.threshold ≤ overstatedVerifiableClaim.quantity ∧
      ¬ MatchesPhaseAClaim overstatedVerifiableClaim
        canonicalStatement.claim ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim := by
  refine ⟨by decide, ?_, valid_rejection_case.2.1⟩
  intro h
  have hcanon := credentialFoundationCapstone1888_PARTIAL.1
  have h1 : overstatedVerifiableClaim.quantity = herdClaim.quantity :=
    h.2.1
  have h2 : canonicalVerifiableClaim.quantity = herdClaim.quantity :=
    hcanon.2.1
  rw [← h2] at h1
  exact (by decide : ¬ (20 : Nat) = 12) h1

/-- Hollow audit (Test D): the bridge conclusion is not a supplied
field of the statement. The identical canonical statement bridges to
the canonical verifiable claim and does not bridge to the overstated
one, although both quantities meet its threshold; which claim the
statement is about is decided by the Stage 1881 matching relation,
not by any statement field. -/
theorem statement_bridge_not_supplied_hollow :
    StatementMatchesVerifiableClaim canonicalStatement
        canonicalVerifiableClaim ∧
      ¬ StatementMatchesVerifiableClaim canonicalStatement
        overstatedVerifiableClaim ∧
      canonicalStatement.threshold ≤ canonicalVerifiableClaim.quantity ∧
      canonicalStatement.threshold ≤
        overstatedVerifiableClaim.quantity :=
  ⟨witness_1889_waveI_bridge.1,
    fun h => statement_bridge_drop_NEGATIVE.2.1 h.1,
    by decide, by decide⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.probEvent_le_one
#print axioms InstitutionalAccessControl.probEvent_or_le
#print axioms InstitutionalAccessControl.publicPrivateStatementSplit1889_PARTIAL
#print axioms InstitutionalAccessControl.witness_1889
#print axioms InstitutionalAccessControl.split_drop_NEGATIVE
#print axioms InstitutionalAccessControl.statement_verifiableClaim_bridge_1889
#print axioms InstitutionalAccessControl.witness_1889_waveI_bridge
#print axioms InstitutionalAccessControl.statement_bridge_drop_NEGATIVE
#print axioms InstitutionalAccessControl.statement_bridge_not_supplied_hollow
