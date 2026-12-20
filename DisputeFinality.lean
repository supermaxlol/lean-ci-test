/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DisputeAudit
import FormedDispute

/-!
# Disputes, reversals and settlement finality (Stage 1068)

Stage 1063 only adds recognitions. Here a recognition can be challenged while its window is open.
The institution keeps four sets of event identifiers: recognised (`recog`), final, reversed and paid.

* recognise `i`: `i` is admitted, not recognised and not reversed before.
* reverse `i`: `i` is recognised, not yet final, and the challenge is upheld. It leaves the
  recognised set and joins the reversed set.
* finalise `i`: `i` is recognised and its challenge window has closed.
* pay `i`: `i` is final and not yet paid.

The admission rule `adm`, the ruling `upholds` and the window `closed` are supplied from outside.

* `reach_inv`: in every reachable state, final events are recognised, paid events are final, no
  reversed event is recognised, and every recognised event was admitted.
* `paid_final`: a paid event was admitted, is final and was never reversed.
* `step_final`: one step never removes an event from the final set or the recognised set it lies in.
* `run_final`: finality holds for ever. Once final, an event stays final and recognised along
  every later run.
* `reversed_unpaid`: a reversed event is never paid.
* `reverse_needs_open`: a reversal needs an event that is not yet final.

Built on earlier stages: Stage 413 proves the claim-level version for a protection pool, and it
is used here as `audit_conservation` (funds plus payouts are conserved), `audit_paid_attested`
(every paid claim was attested) and `audit_paid_upheld` (a paid disputed claim was upheld).
`funded_dispute` is Stage 793's `formed_dispute`: the claims register runs inside the funded
productive cycle from a formation equilibrium. What this stage adds is the challenge window and
finality.

**Not claimed here.** That rulings are correct. Appeals beyond one challenge. Reversal of a payment
after it was made.
-/

namespace DisputeFinality

/-- The institution's record. -/
structure St where
  recog : Finset ℕ
  fin : Finset ℕ
  rev : Finset ℕ
  paid : Finset ℕ

/-- One step. -/
inductive Step (adm upholds closed : ℕ → Prop) : St → St → Prop
  | recognise (s : St) (i : ℕ) (ha : adm i) (h1 : i ∉ s.recog) (h2 : i ∉ s.rev) :
      Step adm upholds closed s { s with recog := insert i s.recog }
  | reverse (s : St) (i : ℕ) (h1 : i ∈ s.recog) (h2 : i ∉ s.fin) (hu : upholds i) :
      Step adm upholds closed s { s with recog := s.recog.erase i, rev := insert i s.rev }
  | finalise (s : St) (i : ℕ) (h1 : i ∈ s.recog) (hc : closed i) :
      Step adm upholds closed s { s with fin := insert i s.fin }
  | pay (s : St) (i : ℕ) (h1 : i ∈ s.fin) (h2 : i ∉ s.paid) :
      Step adm upholds closed s { s with paid := insert i s.paid }

/-- The empty record. -/
def init : St := ⟨∅, ∅, ∅, ∅⟩

/-- Reachable records. -/
inductive Reach (adm upholds closed : ℕ → Prop) : St → Prop
  | init : Reach adm upholds closed init
  | step {s t : St} : Reach adm upholds closed s → Step adm upholds closed s t →
      Reach adm upholds closed t

/-- The invariant. -/
def Inv (adm : ℕ → Prop) (s : St) : Prop :=
  s.fin ⊆ s.recog ∧ s.paid ⊆ s.fin ∧ Disjoint s.rev s.recog ∧ ∀ i ∈ s.recog, adm i

variable {adm upholds closed : ℕ → Prop}

theorem inv_step {s t : St} (hi : Inv adm s) (h : Step adm upholds closed s t) : Inv adm t := by
  obtain ⟨hfr, hpf, hd, ha⟩ := hi
  cases h with
  | recognise i hai h1 h2 =>
    refine ⟨hfr.trans (Finset.subset_insert _ _), hpf, ?_, ?_⟩
    · exact Finset.disjoint_insert_right.2 ⟨h2, hd⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hai
      · exact ha j hj
  | reverse i h1 h2 hu =>
    refine ⟨?_, hpf, ?_, fun j hj => ha j (Finset.mem_of_mem_erase hj)⟩
    · intro j hj
      exact Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hj), hfr hj⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase _ _, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd⟩
  | finalise i h1 hc =>
    refine ⟨Finset.insert_subset h1 hfr, hpf.trans (Finset.subset_insert _ _), hd, ha⟩
  | pay i h1 h2 =>
    exact ⟨hfr, Finset.insert_subset h1 hpf, hd, ha⟩

theorem reach_inv {s : St} (h : Reach adm upholds closed s) : Inv adm s := by
  induction h with
  | init => exact ⟨by simp [init], by simp [init], by simp [init], by simp [init]⟩
  | step _ hst ih => exact inv_step ih hst

theorem paid_final {s : St} (h : Reach adm upholds closed s) {i : ℕ} (hi : i ∈ s.paid) :
    adm i ∧ i ∈ s.fin ∧ i ∉ s.rev := by
  obtain ⟨hfr, hpf, hd, ha⟩ := reach_inv h
  have hf := hpf hi
  exact ⟨ha i (hfr hf), hf, fun hr => Finset.disjoint_left.1 hd hr (hfr hf)⟩

theorem step_final {s t : St} (hi : Inv adm s) (h : Step adm upholds closed s t) {i : ℕ}
    (hf : i ∈ s.fin) : i ∈ t.fin ∧ i ∈ t.recog := by
  have hr := hi.1 hf
  cases h with
  | recognise j _ _ _ => exact ⟨hf, Finset.mem_insert_of_mem hr⟩
  | reverse j h1 h2 _ => exact ⟨hf, Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hf), hr⟩⟩
  | finalise j _ _ => exact ⟨Finset.mem_insert_of_mem hf, hr⟩
  | pay j _ _ => exact ⟨hf, hr⟩

/-- Runs between records. -/
inductive Run (adm upholds closed : ℕ → Prop) : St → St → Prop
  | refl (s : St) : Run adm upholds closed s s
  | tail {s t u : St} : Run adm upholds closed s t → Step adm upholds closed t u →
      Run adm upholds closed s u

theorem run_inv {s t : St} (hi : Inv adm s) (h : Run adm upholds closed s t) : Inv adm t := by
  induction h with
  | refl => exact hi
  | tail _ hst ih => exact inv_step ih hst

theorem run_final {s t : St} (hi : Inv adm s) (h : Run adm upholds closed s t) {i : ℕ}
    (hf : i ∈ s.fin) : i ∈ t.fin ∧ i ∈ t.recog := by
  induction h with
  | refl => exact ⟨hf, hi.1 hf⟩
  | tail hr hst ih => exact step_final (run_inv hi hr) hst ih.1

theorem reversed_unpaid {s : St} (h : Reach adm upholds closed s) {i : ℕ} (hr : i ∈ s.rev) :
    i ∉ s.paid := fun hp => (paid_final h hp).2.2 hr

theorem reverse_needs_open {s t : St} (h : Step adm upholds closed s t) {i : ℕ}
    (hrev : i ∈ t.rev) (hnew : i ∉ s.rev) : i ∉ s.fin := by
  cases h with
  | reverse j _ h2 _ =>
    rcases Finset.mem_insert.1 hrev with rfl | h
    · exact h2
    · exact absurd h hnew
  | _ => exact absurd hrev hnew

/-- Stage 413: pool funds plus payouts are conserved. -/
alias audit_conservation := DisputeAudit.conservation

/-- Stage 413: every paid claim was attested. -/
alias audit_paid_attested := DisputeAudit.paid_attested

/-- Stage 413: a paid disputed claim was upheld. -/
alias audit_paid_upheld := DisputeAudit.paid_disputed_upheld

/-- Stage 793: the claims register inside the funded cycle. -/
alias funded_dispute := FormedDispute.formed_dispute

/-- Connect witness (Stage 1068): `paid_final` applied to the concrete
reachable run recognise 1, finalise 1, pay 1 (admission and window-closed
always true): the paid event is admitted, final and never reversed. -/
theorem witness_paid_final :
    (fun _ : ℕ => True) 1 ∧
      1 ∈ ({ init with recog := {1}, fin := {1}, paid := {1} } : St).fin ∧
      1 ∉ ({ init with recog := {1}, fin := {1}, paid := {1} } : St).rev := by
  have h1 : Reach (fun _ => True) (fun _ => False) (fun _ => True)
      { init with recog := {1} } :=
    Reach.step Reach.init
      (Step.recognise init 1 trivial (by simp [init]) (by simp [init]))
  have h2 : Reach (fun _ => True) (fun _ => False) (fun _ => True)
      { init with recog := {1}, fin := {1} } :=
    Reach.step h1 (Step.finalise _ 1 (by simp) trivial)
  have h3 : Reach (fun _ => True) (fun _ => False) (fun _ => True)
      { init with recog := {1}, fin := {1}, paid := {1} } :=
    Reach.step h2 (Step.pay _ 1 (by simp) (by simp [init]))
  exact paid_final h3 (by simp)

/-- Connect NEGATIVE (Stage 1068): dropping the named hypothesis `Reach`
(reachability) in `paid_final` breaks its conclusion in the same record
shape: a record that merely lists event 1 as paid, with admission always
false and nothing final, does not satisfy the conclusion. -/
theorem paid_final_NEGATIVE :
    ¬ ((fun _ : ℕ => False) 1 ∧ 1 ∈ (⟨∅, ∅, ∅, {1}⟩ : St).fin ∧
      1 ∉ (⟨∅, ∅, ∅, {1}⟩ : St).rev) := by
  simp

end DisputeFinality

#print axioms DisputeFinality.inv_step
#print axioms DisputeFinality.reach_inv
#print axioms DisputeFinality.paid_final
#print axioms DisputeFinality.step_final
#print axioms DisputeFinality.run_inv
#print axioms DisputeFinality.run_final
#print axioms DisputeFinality.reversed_unpaid
#print axioms DisputeFinality.reverse_needs_open
#print axioms DisputeFinality.audit_conservation
#print axioms DisputeFinality.audit_paid_attested
#print axioms DisputeFinality.audit_paid_upheld
#print axioms DisputeFinality.funded_dispute
#print axioms DisputeFinality.witness_paid_final
#print axioms DisputeFinality.paid_final_NEGATIVE
