/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventEconomy

/-!
# From recognised states to rights and obligations (Stage 1102)

**Results.**
* `init_owes_nothing`: at the initial dispute state no one is owed anything.
* `paid_sourced`: every obligation in the paid book comes from a contract in the book and a
  recorded event of its trigger kind that is final and not reversed.
* `rights_balance`: at any state, total duties equal total rights, summed over parties.
* `step_paid`, `run_paid`, `settled_mono`: dispute steps never remove a payment, so the
  amount settled never falls along a run.
* `settled_falls_without_run_NEGATIVE` (NEGATIVE): without a run between the states, the
  settled amount can fall.

**Built on.** Stage 1064 (`book_source`, `duty_eq_right`, `no_recognition_no_duty`), Stage
1068 (`paid_final`), Stage 1100 (`payable_mono`).

**Not claimed here.** That obligations are met in money. Settlement is Stage 1104.
-/

namespace StatesToRights

open EscPrimitives DisputeFinality RightsObligations EventEconomy

variable {P K : Type*} [DecidableEq K]

theorem init_owes_nothing (cs : List (Contract P K)) (h : List (Event K)) :
    book cs h DisputeFinality.init.paid = [] :=
  no_recognition_no_duty cs h

theorem paid_sourced {adm upholds closed : ℕ → Prop} {s : St}
    (hs : Reach adm upholds closed s) {cs : List (Contract P K)} {h : List (Event K)}
    {o : Obligation P} (ho : o ∈ book cs h s.paid) :
    ∃ c ∈ cs, ∃ e ∈ h, e.kind = c.trigger ∧ o = ⟨c.payer, c.payee, c.amount, e.id⟩ ∧
      e.id ∈ s.fin ∧ e.id ∉ s.rev := by
  obtain ⟨c, hc, e, he, hp, hk, rfl⟩ := book_source ho
  obtain ⟨-, hf, hr⟩ := paid_final hs hp
  exact ⟨c, hc, e, he, hk, rfl, hf, hr⟩

theorem rights_balance [DecidableEq P] [Fintype P] (cs : List (Contract P K))
    (h : List (Event K)) (R : Finset ℕ) :
    ∑ p, duty (book cs h R) p = ∑ p, right (book cs h R) p :=
  duty_eq_right _

theorem step_paid {adm upholds closed : ℕ → Prop} {s t : St}
    (h : Step adm upholds closed s t) : s.paid ⊆ t.paid := by
  cases h with
  | pay => exact Finset.subset_insert _ _
  | _ => exact subset_rfl

theorem run_paid {adm upholds closed : ℕ → Prop} {s t : St}
    (h : Run adm upholds closed s t) : s.paid ⊆ t.paid := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hst ih => exact ih.trans (step_paid hst)

theorem settled_mono {adm upholds closed : ℕ → Prop} {s t : St}
    (h : Run adm upholds closed s t) (cs : List (Contract P K)) (hh : List (Event K)) :
    payable cs hh s.paid ≤ payable cs hh t.paid :=
  payable_mono cs hh (run_paid h)

/-- NEGATIVE. Drop the run in `settled_mono`.
The first state pays event `0`. The second state pays nothing.
No run joins them. The settled amount falls from one to zero. -/
theorem settled_falls_without_run_NEGATIVE :
    ¬ Run (fun _ => True) (fun _ => True) (fun _ => True)
        (⟨∅, ∅, ∅, {0}⟩ : St) (⟨∅, ∅, ∅, ∅⟩ : St) ∧
      ¬ payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
        payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) (∅ : Finset ℕ) := by
  have hpay : payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) = 1 := by
    simp [payable, total, book, triggered, Fires, oblig]
  have hnone : payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) (∅ : Finset ℕ) = 0 := by
    simp [payable, total, book, triggered, Fires]
  refine ⟨fun hrun => ?_, by simp [hpay, hnone]⟩
  have hsub := run_paid hrun
  change ({0} : Finset ℕ) ⊆ ∅ at hsub
  exact (by simp : (0 : ℕ) ∉ (∅ : Finset ℕ)) (hsub (by simp))

end StatesToRights

#print axioms StatesToRights.settled_falls_without_run_NEGATIVE
#print axioms StatesToRights.init_owes_nothing
#print axioms StatesToRights.paid_sourced
#print axioms StatesToRights.rights_balance
#print axioms StatesToRights.step_paid
#print axioms StatesToRights.run_paid
#print axioms StatesToRights.settled_mono
