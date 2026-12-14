/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceGate
import AtomicEscrow
import EscPrimitives

/-!
# Event identity, histories, dates and provenance (Stage 1061)

A history is a list of events. It is *well formed* when no two events share an identifier and
dates never go back. Each event carries a provenance: the finite set of attesters who reported it.

* `wf_nil`: the empty history is well formed.
* `wf_append`: adding an event with a fresh identifier and a date no earlier than every recorded
  date keeps the history well formed.
* `wf_prefix`: every prefix of a well-formed history is well formed.
* `id_determines`: in a well-formed history an identifier names one event. Two recorded events
  with the same identifier are equal.
* `find_id`: looking an identifier up finds the recorded event with that identifier.
* `wf_time_mono`: an event recorded earlier has a date no later than one recorded after it.
* `provenance_nonempty`: if every recorded event needs at least one attester, every event in
  the history has one.

Built on earlier stages:

* `gated_log_prefix` is Stage 428's `log_prefix`: the record of executed transitions of the
  canonical run is append-only, so it is a history in the sense used here.
* `gated_replay` is Stage 428's `replay_log`: an auditor with the record and the initial state
  recomputes the state exactly.
* `stored_event_identity` is the escrow store's `eventRow_injective`: stored event rows identify
  their events, so identity is kept when events are written down.

**Not claimed here.** That dates or provenance are true in the world. Clock agreement between
institutions.
-/

namespace EventHistory

open EscPrimitives

variable {K : Type*}

/-- A well-formed history: distinct identifiers and nondecreasing dates. -/
def WF (h : List (Event K)) : Prop :=
  (h.map Event.id).Nodup ∧ h.Pairwise fun a b => a.time ≤ b.time

theorem wf_nil : WF ([] : List (Event K)) := ⟨List.nodup_nil, List.Pairwise.nil⟩

theorem wf_append {h : List (Event K)} {e : Event K} (hw : WF h)
    (hid : e.id ∉ h.map Event.id) (ht : ∀ a ∈ h, a.time ≤ e.time) : WF (h ++ [e]) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hw.1, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hxy; subst hy; exact hid hx
  · rw [List.pairwise_append]
    exact ⟨hw.2, List.pairwise_singleton _ _, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; exact hb ▸ ht a ha⟩

theorem wf_prefix {h h' : List (Event K)} (hw : WF h) (hp : h' <+: h) : WF h' :=
  ⟨hw.1.sublist (hp.sublist.map _), hw.2.sublist hp.sublist⟩

theorem id_determines {h : List (Event K)} (hw : WF h) {a b : Event K} (ha : a ∈ h) (hb : b ∈ h)
    (hab : a.id = b.id) : a = b :=
  List.inj_on_of_nodup_map hw.1 ha hb hab

theorem find_id {h : List (Event K)} (hw : WF h) {e : Event K} (he : e ∈ h) :
    h.find? (fun a => decide (a.id = e.id)) = some e := by
  have hs : (h.find? (fun a => decide (a.id = e.id))).isSome :=
    List.find?_isSome.2 ⟨e, he, by simp⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
  have hmem := List.mem_of_find?_eq_some ha
  have hid : a.id = e.id := by
    have := List.find?_some ha
    simpa using this
  rw [ha, id_determines hw hmem he hid]

theorem wf_time_mono {h₁ h₂ : List (Event K)} (hw : WF (h₁ ++ h₂)) {a b : Event K}
    (ha : a ∈ h₁) (hb : b ∈ h₂) : a.time ≤ b.time :=
  (List.pairwise_append.1 hw.2).2.2 a ha b hb

/-- Provenance: who reported each event. -/
theorem provenance_nonempty {A : Type*} (prov : Event K → Finset A) {h : List (Event K)}
    (hreq : ∀ e ∈ h, (prov e).Nonempty) {e : Event K} (he : e ∈ h) : ∃ a, a ∈ prov e :=
  hreq e he

/-- Stage 428: the executed record is append-only. -/
alias gated_log_prefix := EvidenceGate.log_prefix

/-- Stage 428: the record replays to the state. -/
alias gated_replay := EvidenceGate.replay_log

/-- Escrow store: stored event rows identify their events. -/
alias stored_event_identity := AtomicEscrow.eventRow_injective

end EventHistory

#print axioms EventHistory.wf_nil
#print axioms EventHistory.wf_append
#print axioms EventHistory.wf_prefix
#print axioms EventHistory.id_determines
#print axioms EventHistory.find_id
#print axioms EventHistory.wf_time_mono
#print axioms EventHistory.provenance_nonempty
#print axioms EventHistory.gated_log_prefix
#print axioms EventHistory.gated_replay
#print axioms EventHistory.stored_event_identity
