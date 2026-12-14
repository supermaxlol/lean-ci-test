/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventEconomy

/-!
# From events and evidence to recognised states (Stage 1101)

**Results.**
* `state_valid`: every reachable dispute state under the evidence rule of Stage 1069 has paid
  inside final, final inside recognised, no reversed event recognised, and every recognised
  identifier names a recorded event that an on-time authorised quorum admitted.
* `recognised_happened`: if honest reporters report the truth and fewer than `k` authorised
  reporters are dishonest, every recognised event happened. So every paid event happened.
* `recognition_not_truth_1069` (NEGATIVE): without the honesty bound, a quorum can recognise an
  event that did not happen.

**Built on.** Stage 1062 (`honest_quorum_true`), Stage 1068 (`reach_inv`), Stage 1069
(`admRule`, `recognition_not_truth`).

**Not claimed here.** That reporters are honest. Honesty is an assumption about the evidence
system, and Stages 1051-1058 give the incentive conditions under which it holds.
-/

namespace EventsToStates

open EscPrimitives EvidenceAdmission DisputeFinality

variable {A K : Type*}

theorem state_valid {h : List (Event K)} {auth : Finset A} {k w : ℕ} {r : ℕ → A → Bool}
    {tf : ℕ → ℕ} {upholds closed : ℕ → Prop} {s : St}
    (hs : Reach (EscTransition.admRule h auth k w r tf) upholds closed s) :
    s.paid ⊆ s.fin ∧ s.fin ⊆ s.recog ∧ Disjoint s.rev s.recog ∧
      ∀ i ∈ s.recog, ∃ e ∈ h, e.id = i ∧ Admits auth k w (r i) (tf i) e := by
  obtain ⟨hfr, hpf, hd, ha⟩ := reach_inv hs
  exact ⟨hpf, hfr, hd, ha⟩

theorem recognised_happened {h : List (Event K)} {auth : Finset A} {k w : ℕ}
    {r : ℕ → A → Bool} {tf : ℕ → ℕ} {upholds closed : ℕ → Prop} {s : St}
    (hs : Reach (EscTransition.admRule h auth k w r tf) upholds closed s)
    (happened : ℕ → Prop) [DecidablePred happened] (honest : A → Prop) [DecidablePred honest]
    (htruth : ∀ i, ∀ a ∈ auth, honest a → r i a = decide (happened i))
    (hfew : (auth.filter fun a => ¬ honest a).card < k) :
    (∀ i ∈ s.recog, happened i) ∧ ∀ i ∈ s.paid, happened i := by
  have hr : ∀ i ∈ s.recog, happened i := by
    intro i hi
    obtain ⟨-, -, -, hadm⟩ := state_valid hs
    obtain ⟨e, -, -, he⟩ := hadm i hi
    exact honest_quorum_true honest (htruth i) hfew he
  obtain ⟨hpf, hfr, -, -⟩ := state_valid hs
  exact ⟨hr, fun i hi => hr i (hfr (hpf hi))⟩

/-- Stage 1069 (NEGATIVE): recognition is not truth. -/
alias recognition_not_truth_1069 := EscTransition.recognition_not_truth

end EventsToStates

#print axioms EventsToStates.state_valid
#print axioms EventsToStates.recognised_happened
#print axioms EventsToStates.recognition_not_truth_1069
