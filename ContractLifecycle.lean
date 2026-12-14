/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EscrowDispatcher
import EscPrimitives

/-!
# Contract execution, amendment, transfer, expiry and termination (Stage 1066)

A live contract has terms, an expiry date, a version number and a status. Five steps change it,
and every one needs the contract to be active.

* amend: both parties consent; the parties stay the same; the version goes up by one.
* transfer: the payee and the new payee consent; the payee changes; nothing else changes.
* expire: the expiry date has come.
* terminate: both parties consent.
* settle: the contract is discharged.

* `step_from_active`: every step starts from an active contract.
* `terminal_absorbing`: an expired, terminated or settled contract takes no further step.
* `run_terminal`: once a contract leaves the active status, every later state of it is the same.
* `step_payer`: no step changes the payer, so a debt never moves to someone who did not agree.
* `terms_change_consent`: any change of terms has the current payee's consent.
* `transfer_amount`: a transfer keeps the amount and the trigger.
* `step_version`: the version never goes down.

Built on earlier stages: `escrow_guarded_step` is the escrow dispatcher's `guarded_step`. Escrow
funding, settlement, release, cancellation and refund already run as guarded steps; the lifecycle
here is the same pattern for a contract's terms.

**Not claimed here.** Novation of the payer. Partial settlement. Who may sign for a party.
-/

namespace ContractLifecycle

open EscPrimitives

/-- Contract status. -/
inductive Status
  | active | expired | terminated | settled
  deriving DecidableEq

/-- A live contract. -/
structure Live (P K : Type*) where
  terms : Contract P K
  expiry : ℕ
  version : ℕ
  status : Status

variable {P K : Type*}

/-- One lifecycle step, given who consents and the current date. -/
inductive Step (consents : P → Prop) (now : ℕ) : Live P K → Live P K → Prop
  | amend (l : Live P K) (c' : Contract P K) (h : l.status = .active)
      (hp : consents l.terms.payer) (hq : consents l.terms.payee)
      (hpay : c'.payer = l.terms.payer) (hpe : c'.payee = l.terms.payee) :
      Step consents now l { l with terms := c', version := l.version + 1 }
  | transfer (l : Live P K) (q : P) (h : l.status = .active) (hc : consents l.terms.payee)
      (hq : consents q) (hne : q ≠ l.terms.payer) :
      Step consents now l { l with terms := { l.terms with payee := q } }
  | expire (l : Live P K) (h : l.status = .active) (ht : l.expiry ≤ now) :
      Step consents now l { l with status := .expired }
  | terminate (l : Live P K) (h : l.status = .active) (hp : consents l.terms.payer)
      (hq : consents l.terms.payee) : Step consents now l { l with status := .terminated }
  | settle (l : Live P K) (h : l.status = .active) : Step consents now l { l with status := .settled }

variable {consents : P → Prop} {now : ℕ}

theorem step_from_active {l l' : Live P K} (h : Step consents now l l') : l.status = .active := by
  cases h <;> assumption

theorem terminal_absorbing {l l' : Live P K} (hl : l.status ≠ .active) :
    ¬ Step consents now l l' := fun h => hl (step_from_active h)

/-- Runs of steps, with the date allowed to change at each step. -/
inductive Run (consents : P → Prop) : Live P K → Live P K → Prop
  | refl (l : Live P K) : Run consents l l
  | tail {l m n : Live P K} (t : ℕ) : Run consents l m → Step consents t m n → Run consents l n

theorem run_terminal {l l' : Live P K} (hl : l.status ≠ .active) (h : Run consents l l') :
    l' = l := by
  induction h with
  | refl => rfl
  | tail t _ hst ih => subst ih; exact absurd hst (terminal_absorbing hl)

theorem step_payer {l l' : Live P K} (h : Step consents now l l') :
    l'.terms.payer = l.terms.payer := by
  cases h with
  | amend c' _ _ _ hpay _ => exact hpay
  | _ => rfl

theorem terms_change_consent {l l' : Live P K} (h : Step consents now l l')
    (hc : l'.terms ≠ l.terms) : consents l.terms.payee := by
  cases h with
  | amend _ _ _ hq _ _ => exact hq
  | transfer _ _ hc' _ _ => exact hc'
  | _ => exact absurd rfl hc

theorem transfer_amount {l : Live P K} {q : P} :
    ({ l.terms with payee := q } : Contract P K).amount = l.terms.amount ∧
      ({ l.terms with payee := q } : Contract P K).trigger = l.terms.trigger := ⟨rfl, rfl⟩

theorem step_version {l l' : Live P K} (h : Step consents now l l') : l.version ≤ l'.version := by
  cases h with
  | amend => exact Nat.le_succ _
  | _ => exact le_rfl

/-- Escrow dispatcher: escrow events run as guarded steps. -/
alias escrow_guarded_step := EscrowDispatcher.guarded_step

end ContractLifecycle

#print axioms ContractLifecycle.step_from_active
#print axioms ContractLifecycle.terminal_absorbing
#print axioms ContractLifecycle.run_terminal
#print axioms ContractLifecycle.step_payer
#print axioms ContractLifecycle.terms_change_consent
#print axioms ContractLifecycle.transfer_amount
#print axioms ContractLifecycle.step_version
#print axioms ContractLifecycle.escrow_guarded_step
