/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventsToStates
import ComputeLifecycleFinance

/-!
# Compute jobs as ESC events, states and rights (Stage 1142)

A compute operator sells jobs. A finished job and an outage are events in the ESC sense
(`EscPrimitives.Event`). The buyer's use contract pays the operator `price` per recognised finished
job; a service contract pays the buyer `penalty` per recognised outage.

* `buyer_owes`, `operator_owes`: what each contract owes is its amount times the number of
  recognised trigger events (Stage 1064 `duty_contract`).
* `nothing_unrecognised`: with nothing recognised, nothing is owed. Settlement reads recognition,
  not metering.
* `more_recognised_more_owed`: recognising more events never lowers what is owed (Stage 1069).
* `all_metered`: when every recorded finished job is recognised, the buyer owes `price` times the
  number of finished jobs in the history.
* `recognised_job_done`: if honest attesters report the truth and fewer than `k` authorised
  attesters are dishonest, a recognised job was done (Stage 1062).
* `certified_not_done` (NEGATIVE): an on-time authorised quorum gets a job recognised whether or not
  it was done, and the buyer then owes `price` for it. Certified is not true.
* `reach_consistent`: along any reachable dispute state of the ESC machine, what is paid on the
  compute book is at most what is final, which is at most what is recognised (Stage 1100).

**Built on.** Stage 1060 `EscPrimitives` (`Event`, `Contract`, `Fires`, `triggered`, `triggered_empty`),
Stage 1064 (`duty_contract`), Stage 1069 (`total_mono`), Stage 1062 (`honest_quorum_true`,
`false_recognised`), Stage 1100 (`institutional_consistent`), Stage 1101 (`EventsToStates`).

**Status: PROVED** for the stated contracts.

**Not claimed.** That attesters are honest, or how a real metering system produces reports.
-/

namespace ComputeEventStateContracts

open EscPrimitives

/-- Compute events. -/
inductive JobKind
  | done
  | outage
  deriving DecidableEq

variable {P A : Type*}

/-- The buyer pays the operator `price` per recognised finished job. -/
def useContract (buyer op : P) (price : ℕ) : Contract P JobKind := ⟨buyer, op, .done, price⟩

/-- The operator pays the buyer `penalty` per recognised outage. -/
def serviceContract (op buyer : P) (penalty : ℕ) : Contract P JobKind := ⟨op, buyer, .outage, penalty⟩

/-- **What the buyer owes.** -/
theorem buyer_owes (buyer op : P) (price : ℕ) (h : List (Event JobKind)) (R : Finset ℕ) :
    RightsObligations.total (triggered (useContract buyer op price) h R) =
      price * h.countP fun e => decide (e.id ∈ R ∧ e.kind = .done) := by
  rw [RightsObligations.duty_contract]; rfl

/-- **What the operator owes for outages.** -/
theorem operator_owes (op buyer : P) (penalty : ℕ) (h : List (Event JobKind)) (R : Finset ℕ) :
    RightsObligations.total (triggered (serviceContract op buyer penalty) h R) =
      penalty * h.countP fun e => decide (e.id ∈ R ∧ e.kind = .outage) := by
  rw [RightsObligations.duty_contract]; rfl

/-- **Nothing is owed for what is not recognised.** -/
theorem nothing_unrecognised (c : Contract P JobKind) (h : List (Event JobKind)) :
    triggered c h ∅ = [] := triggered_empty c h

/-- **More recognition never lowers what is owed.** -/
theorem more_recognised_more_owed (c : Contract P JobKind) (h : List (Event JobKind))
    {R R' : Finset ℕ} (hR : R ⊆ R') :
    RightsObligations.total (triggered c h R) ≤ RightsObligations.total (triggered c h R') :=
  EscTransition.total_mono hR

/-- **When every finished job is recognised, the buyer pays for every finished job.** -/
theorem all_metered (buyer op : P) (price : ℕ) (h : List (Event JobKind)) (R : Finset ℕ)
    (hall : ∀ e ∈ h, e.kind = .done → e.id ∈ R) :
    RightsObligations.total (triggered (useContract buyer op price) h R) =
      price * h.countP fun e => decide (e.kind = .done) := by
  rw [buyer_owes]
  congr 1
  apply List.countP_congr
  intro e he
  simp only [decide_eq_true_eq]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨hall e he h1, h1⟩⟩

/-- **Under the honesty bound a recognised job was done.** -/
theorem recognised_job_done {auth : Finset A} {k w t : ℕ} {r : A → Bool} {e : Event JobKind}
    {done : Prop} [Decidable done] (honest : A → Prop) [DecidablePred honest]
    (htruth : ∀ a ∈ auth, honest a → r a = decide done)
    (hfew : (auth.filter fun a => ¬ honest a).card < k)
    (h : EvidenceAdmission.Admits auth k w r t e) : done :=
  EvidenceAdmission.honest_quorum_true honest htruth hfew h

/-- **NEGATIVE: certified is not done.** A quorum on time gets the job recognised, and once its
identifier is recognised the buyer owes for it, whatever happened. -/
theorem certified_not_done {auth : Finset A} {k w t : ℕ} {r : A → Bool} (buyer op : P)
    (price : ℕ) (e : Event JobKind) (hdone : e.kind = .done) (hk : k ≤ EvidenceAdmission.authYes auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w) :
    EvidenceAdmission.Admits auth k w r t e ∧
      RightsObligations.total (triggered (useContract buyer op price) [e] {e.id}) = price := by
  refine ⟨EvidenceAdmission.false_recognised hk h1 h2, ?_⟩
  rw [buyer_owes]
  simp [hdone]

/-- **Paid, final and recognised are ordered on the compute book.** -/
theorem reach_consistent {adm upholds closed : ℕ → Prop} {s : DisputeFinality.St}
    (hs : DisputeFinality.Reach adm upholds closed s) (cs : List (Contract P JobKind))
    (h : List (Event JobKind)) :
    EventEconomy.payable cs h s.paid ≤ EventEconomy.payable cs h s.fin ∧
      EventEconomy.payable cs h s.fin ≤ EventEconomy.payable cs h s.recog := by
  obtain ⟨a, b, -, -⟩ := EventEconomy.institutional_consistent hs cs h
  exact ⟨a, b⟩

end ComputeEventStateContracts

#print axioms ComputeEventStateContracts.buyer_owes
#print axioms ComputeEventStateContracts.operator_owes
#print axioms ComputeEventStateContracts.nothing_unrecognised
#print axioms ComputeEventStateContracts.more_recognised_more_owed
#print axioms ComputeEventStateContracts.all_metered
#print axioms ComputeEventStateContracts.recognised_job_done
#print axioms ComputeEventStateContracts.certified_not_done
#print axioms ComputeEventStateContracts.reach_consistent
