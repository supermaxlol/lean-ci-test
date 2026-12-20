/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CanonicalState
import EscPrimitives

/-!
# Rights and obligations from recognised states (Stage 1064)

Contracts turn recognised events into obligations through `triggered` (Stage 1060). A book is a
list of contracts; its obligations are those of every contract. A payee's right is the total owed
to it, and a payer's duty is the total it owes.

* `triggered_mono`: recognising more events never removes an obligation. Every obligation under
  `R` is still there under any `R' ⊇ R`.
* `book_source`: every obligation of a book comes from one of its contracts and a recognised
  event of that contract's trigger kind.
* `duty_eq_right`: the total owed by everyone equals the total owed to everyone. Every duty is
  someone's right.
* `duty_contract`: the duty a contract creates is its amount times the number of recognised
  trigger events.
* `no_recognition_no_duty`: with nothing recognised, no one owes anything.

Built on earlier stages: `canonical_accounting` is Stage 409's `step_accounting`. In the canonical
state every reported loss is met exactly by reserve, pool, owners and write-off, the economy's
form of `duty_eq_right`.

**Not claimed here.** That the contracts were validly formed (Stage 1065), or that obligations are
paid (Stages 1067 and 1068).
-/

namespace RightsObligations

open EscPrimitives

variable {P K : Type*} [DecidableEq K]

/-- All obligations of a book of contracts. -/
def book (cs : List (Contract P K)) (h : List (Event K)) (R : Finset ℕ) : List (Obligation P) :=
  cs.flatMap fun c => triggered c h R

/-- Total amount of a list of obligations. -/
def total (os : List (Obligation P)) : ℕ := (os.map Obligation.amount).sum

/-- What payer `p` owes. -/
def duty [DecidableEq P] (os : List (Obligation P)) (p : P) : ℕ :=
  total (os.filter fun o => o.payer = p)

/-- What payee `p` is owed. -/
def right [DecidableEq P] (os : List (Obligation P)) (p : P) : ℕ :=
  total (os.filter fun o => o.payee = p)

theorem triggered_mono {c : Contract P K} {h : List (Event K)} {R R' : Finset ℕ} (hR : R ⊆ R')
    {o : Obligation P} (ho : o ∈ triggered c h R) : o ∈ triggered c h R' := by
  obtain ⟨e, he, hid, hk, rfl⟩ := triggered_source ho
  simp only [triggered, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨e, ⟨he, hR hid, hk⟩, rfl⟩

theorem book_source {cs : List (Contract P K)} {h : List (Event K)} {R : Finset ℕ}
    {o : Obligation P} (ho : o ∈ book cs h R) :
    ∃ c ∈ cs, ∃ e ∈ h, e.id ∈ R ∧ e.kind = c.trigger ∧ o = ⟨c.payer, c.payee, c.amount, e.id⟩ := by
  obtain ⟨c, hc, ho⟩ := List.mem_flatMap.1 ho
  exact ⟨c, hc, triggered_source ho⟩

theorem total_fiber [DecidableEq P] [Fintype P] (f : Obligation P → P) (os : List (Obligation P)) :
    ∑ p, total (os.filter fun o => f o = p) = total os := by
  induction os with
  | nil => simp [total]
  | cons o os ih =>
    simp only [total, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    have : ∀ p, ((if f o = p then o :: os.filter (fun o => f o = p) else os.filter (fun o => f o = p)).map
        Obligation.amount).sum = (if f o = p then o.amount else 0) +
          ((os.filter fun o => f o = p).map Obligation.amount).sum := by
      intro p; split_ifs <;> simp
    simp only [decide_eq_true_eq] at *
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp

theorem duty_eq_right [DecidableEq P] [Fintype P] (os : List (Obligation P)) :
    ∑ p, duty os p = ∑ p, right os p := by
  unfold duty right
  rw [total_fiber Obligation.payer, total_fiber Obligation.payee]

theorem duty_contract (c : Contract P K) (h : List (Event K)) (R : Finset ℕ) :
    total (triggered c h R) = c.amount * h.countP fun e => decide (Fires c R e) := by
  rw [← triggered_length]
  unfold total triggered oblig
  simp [List.map_map, Function.comp_def, mul_comm]

theorem no_recognition_no_duty (cs : List (Contract P K)) (h : List (Event K)) :
    book cs h ∅ = [] := by
  simp [book, triggered_empty]

/-- Stage 409: losses are met exactly. -/
alias canonical_accounting := CanonicalState.step_accounting

/-- Connect witness (Stage 1064): `duty_eq_right` on the two-obligation book
`[0 owes 1: 7, 1 owes 0: 3]`: total duty equals total right, both `10`. -/
theorem witness_duty_eq_right :
    (∑ p : Fin 2, duty ([⟨0, 1, 7, 1⟩, ⟨1, 0, 3, 2⟩] : List (Obligation (Fin 2))) p) =
        ∑ p : Fin 2, right ([⟨0, 1, 7, 1⟩, ⟨1, 0, 3, 2⟩] : List (Obligation (Fin 2))) p ∧
      (∑ p : Fin 2, duty ([⟨0, 1, 7, 1⟩, ⟨1, 0, 3, 2⟩] : List (Obligation (Fin 2))) p) = 10 := by
  refine ⟨duty_eq_right _, by decide⟩

/-- Connect NEGATIVE (Stage 1064): dropping the named hypothesis `hR`
(`R ⊆ R'`, recognition only grows) in `triggered_mono`, same contract and
history: the obligation sourced at event 1 is triggered under `{1}` but
not under the non-superset `{2}`. -/
theorem triggered_mono_NEGATIVE :
    (⟨0, 1, 7, 1⟩ : Obligation (Fin 2)) ∈
        triggered (⟨0, 1, true, 7⟩ : Contract (Fin 2) Bool)
          [⟨1, 0, true⟩, ⟨2, 0, true⟩] {1} ∧
      (⟨0, 1, 7, 1⟩ : Obligation (Fin 2)) ∉
        triggered (⟨0, 1, true, 7⟩ : Contract (Fin 2) Bool)
          [⟨1, 0, true⟩, ⟨2, 0, true⟩] {2} := by
  constructor <;> decide

end RightsObligations

#print axioms RightsObligations.triggered_mono
#print axioms RightsObligations.book_source
#print axioms RightsObligations.total_fiber
#print axioms RightsObligations.duty_eq_right
#print axioms RightsObligations.duty_contract
#print axioms RightsObligations.no_recognition_no_duty
#print axioms RightsObligations.canonical_accounting
#print axioms RightsObligations.witness_duty_eq_right
#print axioms RightsObligations.triggered_mono_NEGATIVE
