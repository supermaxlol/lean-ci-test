/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceInterface
import MultiAssetGEI

/-!
# Event-State-Contract finance: the primitives (Stage 1060)

The objects of ESC finance, and the one map that links them.

* An `Event K` has an identifier, a date and a kind.
* A `Contract P K` names a payer, a payee, the kind of event that triggers it and the amount owed.
* A recognised state is a finite set of event identifiers: the events the institution accepts.
* An `Obligation P` records who owes whom, how much, and which event created it.
* A `Settlement P` is a transfer that discharges one obligation.

`triggered c h R` lists the obligations that contract `c` creates from the history `h` when the
institution recognises the identifiers in `R`.

* `triggered_nil`, `triggered_empty`: no events, or no recognised events, create no obligation.
* `triggered_source`: every obligation names an event of the history that is recognised and has
  the contract's trigger kind, and carries the contract's parties and amount.
* `settle_of`: settling an obligation pays its amount between its parties and names its source.
* `triggered_length`: the number of obligations is the number of recognised trigger events.

Built on earlier stages: the evidence boundary is Stage 532's. `reads_only_reports_532` says
settlement depends on reports, not on the world, and Stage 1062 builds recognition on that rule.

* `span_basis_invariant`: an invertible change of the payoff basis spans the same payoffs.
* `price_not_probability` (NEGATIVE): the probability of an event does not by itself fix the
  price of a claim on it. Stage 371's `state_prices` (`state_prices_371`) gives the positive result:
  prices come from state prices.

**Not claimed here.** That a recognised event happened. Recognition rules (Stage 1062),
transitions (1063), formation (1065) and finality (1068) come later.
-/

namespace EscPrimitives

/-- An economic event. -/
structure Event (K : Type*) where
  id : ℕ
  time : ℕ
  kind : K
  deriving DecidableEq

/-- A contract: payer, payee, trigger kind, amount owed per trigger event. -/
structure Contract (P K : Type*) where
  payer : P
  payee : P
  trigger : K
  amount : ℕ
  deriving DecidableEq

/-- An obligation and the event that created it. -/
structure Obligation (P : Type*) where
  payer : P
  payee : P
  amount : ℕ
  source : ℕ
  deriving DecidableEq

/-- A settlement: a transfer that discharges an obligation.
Alias of `Obligation`: identical fields, one schema object
(deprecation item 5; `EscIdentification.settleEquiv`). -/
abbrev Settlement (P : Type*) := Obligation P

variable {P K : Type*} [DecidableEq K]

/-- Is event `e` a recognised trigger of contract `c`? -/
def Fires (c : Contract P K) (R : Finset ℕ) (e : Event K) : Prop := e.id ∈ R ∧ e.kind = c.trigger

instance (c : Contract P K) (R : Finset ℕ) (e : Event K) : Decidable (Fires c R e) := by
  unfold Fires; infer_instance

/-- The obligation that contract `c` creates from event `e`. -/
def oblig (c : Contract P K) (e : Event K) : Obligation P := ⟨c.payer, c.payee, c.amount, e.id⟩

/-- The obligations that contract `c` creates from history `h` under recognised set `R`. -/
def triggered (c : Contract P K) (h : List (Event K)) (R : Finset ℕ) : List (Obligation P) :=
  (h.filter fun e => decide (Fires c R e)).map (oblig c)

/-- The settlement that discharges an obligation. -/
def settle (o : Obligation P) : Settlement P := o

theorem triggered_nil (c : Contract P K) (R : Finset ℕ) : triggered c [] R = [] := rfl

theorem triggered_empty (c : Contract P K) (h : List (Event K)) : triggered c h ∅ = [] := by
  simp [triggered, Fires]

theorem triggered_source {c : Contract P K} {h : List (Event K)} {R : Finset ℕ}
    {o : Obligation P} (ho : o ∈ triggered c h R) :
    ∃ e ∈ h, e.id ∈ R ∧ e.kind = c.trigger ∧ o = ⟨c.payer, c.payee, c.amount, e.id⟩ := by
  simp only [triggered, List.mem_map, List.mem_filter, decide_eq_true_eq] at ho
  obtain ⟨e, ⟨he, hf1, hf2⟩, rfl⟩ := ho
  exact ⟨e, he, hf1, hf2, rfl⟩

theorem settle_of (o : Obligation P) :
    (settle o).payer = o.payer ∧ (settle o).payee = o.payee ∧ (settle o).amount = o.amount ∧
      (settle o).source = o.source := ⟨rfl, rfl, rfl, rfl⟩

theorem triggered_length (c : Contract P K) (h : List (Event K)) (R : Finset ℕ) :
    (triggered c h R).length = h.countP fun e => decide (Fires c R e) := by
  simp [triggered, List.countP_eq_length_filter]

/-- Stage 532: settlement reads reports, not the world. -/
alias reads_only_reports_532 := EvidenceInterface.reads_only_reports

/-! ### The payoff basis does not matter

Contracts are written on events. Any invertible change of the payoff basis spans the same
payoffs, so what a set of contracts can deliver does not depend on how the basis is named. -/

open Matrix in
/-- Rewriting a payoff basis `B` through an invertible matrix `T` spans exactly the same payoffs. -/
theorem span_basis_invariant {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (T : Matrix m m ℝ) (B : Matrix m n ℝ) (hT : IsUnit T.det) :
    Set.range (fun θ : m → ℝ => θ ᵥ* (T * B)) = Set.range (fun θ : m → ℝ => θ ᵥ* B) := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ ᵥ* T, by simp [Matrix.vecMul_vecMul]⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨θ ᵥ* T⁻¹, ?_⟩
    simp [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hT]

/-- **Event probability alone does not set a price (NEGATIVE).** Whatever the probability of the
first event, any positive price of a claim that pays one unit on it is supported by positive
state prices. -/
theorem price_not_probability (π : ℝ) (hπ : 0 < π) :
    ∃ q : Fin 2 → ℝ, (∀ s, 0 < q s) ∧ q 0 = π :=
  ⟨![π, 1], by intro s; fin_cases s <;> simp [hπ], rfl⟩

/-- Stage 371: optimal portfolios price assets by state prices, not by probabilities alone. -/
alias state_prices_371 := MultiAssetGEI.state_prices

/-- Connect witness (Stage 1060): `triggered_length` (and the triggered list
itself) for one contract paying 7 from party 0 to party 1 on recognised
`true` events 1 and 3 in a three-event history. -/
theorem witness_triggered_length :
    triggered (⟨0, 1, true, 7⟩ : Contract (Fin 2) Bool)
        [⟨1, 0, true⟩, ⟨2, 0, false⟩, ⟨3, 0, true⟩] {1, 3}
      = [⟨0, 1, 7, 1⟩, ⟨0, 1, 7, 3⟩] ∧
    (triggered (⟨0, 1, true, 7⟩ : Contract (Fin 2) Bool)
        [⟨1, 0, true⟩, ⟨2, 0, false⟩, ⟨3, 0, true⟩] {1, 3}).length = 2 := by
  refine ⟨by decide, ?_⟩
  rw [triggered_length]
  decide

/-- Connect NEGATIVE (Stage 1060): dropping the named hypothesis
`e.id ∈ R` (recognition) in the same model: with only event 3 recognised,
the obligation sourced at event 1 is not triggered. -/
theorem triggered_recognition_NEGATIVE :
    (⟨0, 1, 7, 1⟩ : Obligation (Fin 2)) ∉
      triggered (⟨0, 1, true, 7⟩ : Contract (Fin 2) Bool)
        [⟨1, 0, true⟩, ⟨2, 0, false⟩, ⟨3, 0, true⟩] {3} := by
  decide

end EscPrimitives

#print axioms EscPrimitives.triggered_nil
#print axioms EscPrimitives.triggered_empty
#print axioms EscPrimitives.triggered_source
#print axioms EscPrimitives.settle_of
#print axioms EscPrimitives.triggered_length
#print axioms EscPrimitives.reads_only_reports_532
#print axioms EscPrimitives.span_basis_invariant
#print axioms EscPrimitives.price_not_probability
#print axioms EscPrimitives.state_prices_371
#print axioms EscPrimitives.witness_triggered_length
#print axioms EscPrimitives.triggered_recognition_NEGATIVE
