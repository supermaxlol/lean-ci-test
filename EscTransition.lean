/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EventHistory
import EvidenceAdmission
import RightsObligations
import ContractFormation
import ContractLifecycle
import FinancingClaims
import DisputeFinality

/-!
# The integrated Event-State-Contract transition theorem (Stage 1069)

Stages 1060 to 1068 in one statement. Fix a well-formed history of events (1061), a contract
formed by offer and acceptance (1065), and an institution whose record runs by the dispute and
finality rules of 1068. The admission rule is the evidence rule of 1062: an identifier is admitted
when it names a recorded event whose reports, filed on time, carry an authorised quorum.

A payment is an obligation that the contract creates from the events the institution has paid
(`triggered c h s.paid`, Stages 1060 and 1064).

* `esc_transition`: every payment comes from exactly one recorded event. That event has the
  contract's trigger kind. Its evidence was admissible, it is final and it was never reversed.
  The payment carries the contract's payer, payee and amount, and both parties consented to the
  contract.
* `paid_le_final`: what has been paid never exceeds what final recognitions oblige, and the
  latter never exceeds what all recognitions oblige.
* `payment_claims`: the claims on the payments total what the payments owe, whoever holds them
  after any sales (1067).
* `recognition_not_truth`: an on-time authorised quorum gets any event admitted, so everything
  above is about recorded evidence, not about what happened in the world.

Label: **PROVED** for the chain event, evidence, recognition, contract, obligation, claim and
final settlement in this model. **PARTIAL** for the roadmap goal: the link from these claims to the
prices and ownership of the productive economy (Stage 1024) is not proved.

Built on earlier stages: 1060 to 1068 import Stages 409, 413, 428, 532, 793 and 1012 and the escrow
modules, as each stage note lists. `gated_interface_428` is Stage 428's `gated_interface`: a date
of the canonical run that is certified by evidence meets the date equilibrium and exact loss
accounting of Stage 409. That ties evidence-gated execution to the Stage 409 economy, not yet to
the economy of Stage 1024.

**Not claimed here.** That attesters or rulings are honest. Legal or Shariah validity. The price at
which claims trade.
-/

namespace EscTransition

open EscPrimitives EventHistory EvidenceAdmission ContractFormation DisputeFinality

variable {A P K : Type*} [DecidableEq P] [DecidableEq K]

/-- The evidence rule of Stage 1062 as an admission rule on identifiers. -/
def admRule (h : List (Event K)) (auth : Finset A) (k w : ℕ) (r : ℕ → A → Bool) (tf : ℕ → ℕ)
    (i : ℕ) : Prop :=
  ∃ e ∈ h, e.id = i ∧ Admits auth k w (r i) (tf i) e

theorem esc_transition {h : List (Event K)} (hw : WF h) {auth : Finset A} {k w : ℕ}
    {r : ℕ → A → Bool} {tf : ℕ → ℕ} {upholds closed : ℕ → Prop} {s : St}
    (hs : Reach (admRule h auth k w r tf) upholds closed s)
    {o : Offer P K} {a : Acceptance P K} (hf : Forms o a)
    {x : Obligation P} (hx : x ∈ triggered o.terms h s.paid) :
    ∃ e ∈ h, x.source = e.id ∧ (∀ e' ∈ h, e'.id = e.id → e' = e) ∧ e.kind = o.terms.trigger ∧
      Admits auth k w (r e.id) (tf e.id) e ∧ e.id ∈ s.fin ∧ e.id ∉ s.rev ∧
      x.payer = o.terms.payer ∧ x.payee = o.terms.payee ∧ x.amount = o.terms.amount ∧
      ((o.proposer = o.terms.payer ∧ a.acceptor = o.terms.payee) ∨
        (o.proposer = o.terms.payee ∧ a.acceptor = o.terms.payer)) := by
  obtain ⟨e, he, hpaid, hk, rfl⟩ := triggered_source hx
  obtain ⟨⟨e₀, he₀, hid, hadm⟩, hfin, hrev⟩ := paid_final hs hpaid
  have hee : e₀ = e := id_determines hw he₀ he hid
  subst hee
  exact ⟨e₀, he, rfl, fun e' he' hid' => id_determines hw he' he hid', hk, hadm, hfin, hrev,
    rfl, rfl, rfl, forms_both_consent hf⟩

omit [DecidableEq P] in
theorem total_mono {c : Contract P K} {h : List (Event K)} {R R' : Finset ℕ} (hR : R ⊆ R') :
    RightsObligations.total (triggered c h R) ≤ RightsObligations.total (triggered c h R') := by
  rw [RightsObligations.duty_contract, RightsObligations.duty_contract]
  apply Nat.mul_le_mul_left
  apply List.countP_mono_left
  intro e _ hfe
  simp only [decide_eq_true_eq, Fires] at hfe ⊢
  exact ⟨hR hfe.1, hfe.2⟩

omit [DecidableEq P] in
theorem paid_le_final {adm upholds closed : ℕ → Prop} {s : St}
    (hs : Reach adm upholds closed s) (c : Contract P K) (h : List (Event K)) :
    RightsObligations.total (triggered c h s.paid) ≤ RightsObligations.total (triggered c h s.fin) ∧
      RightsObligations.total (triggered c h s.fin) ≤
        RightsObligations.total (triggered c h s.recog) := by
  obtain ⟨hfr, hpf, -, -⟩ := reach_inv hs
  exact ⟨total_mono hpf, total_mono hfr⟩

omit [DecidableEq P] in
theorem payment_claims (c : Contract P K) (h : List (Event K)) (R : Finset ℕ)
    (sold : FinancingClaims.Claim P → Prop) [DecidablePred sold] (f : P) :
    FinancingClaims.total (((triggered c h R).map FinancingClaims.ofOblig).map
      fun cl => if sold cl then FinancingClaims.assign cl f else cl) =
      RightsObligations.total (triggered c h R) := by
  rw [FinancingClaims.total_assign, FinancingClaims.claims_total]

omit [DecidableEq K] in
theorem recognition_not_truth {h : List (Event K)} {auth : Finset A} {k w : ℕ}
    {r : ℕ → A → Bool} {tf : ℕ → ℕ} {e : Event K} (he : e ∈ h)
    (hk : k ≤ authYes auth (r e.id)) (h1 : e.time ≤ tf e.id) (h2 : tf e.id ≤ e.time + w) :
    admRule h auth k w r tf e.id :=
  ⟨e, he, rfl, false_recognised hk h1 h2⟩

/-- Stage 428: a certified date meets the Stage 409 date equilibrium and exact accounting. -/
alias gated_interface_428 := EvidenceGate.gated_interface

end EscTransition

#print axioms EscTransition.esc_transition
#print axioms EscTransition.total_mono
#print axioms EscTransition.paid_le_final
#print axioms EscTransition.payment_claims
#print axioms EscTransition.recognition_not_truth
#print axioms EscTransition.gated_interface_428
