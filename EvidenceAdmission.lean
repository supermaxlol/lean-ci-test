/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceGate
import EvidenceInterface
import EscPrimitives

/-!
# Evidence admissibility and recognition of an event (Stage 1062)

An event is recognised from reports, not from the world (Stage 532). Here the reports must also be
admissible. Only authorised attesters count, a quorum of `k` of them must report yes, and the
reports must come within `w` dates of the event.

`Admits auth k w r t e`: with authorised set `auth`, quorum `k`, window `w`, reports `r` filed at
date `t`, event `e` is recognised.

* `admits_quorum`: recognition needs at least `k` authorised yes reports.
* `unauthorised_ignored`: reports of attesters outside `auth` never change recognition.
* `early_rejected`, `late_rejected`: reports filed before the event, or after its window, are not
  admissible.
* `honest_quorum_true`: if every honest authorised attester reports the truth and fewer than `k`
  authorised attesters are dishonest, a recognised event happened.
* `false_recognised`: if `k` authorised attesters report yes on time, the event is recognised
  whether or not it happened. Recognition is not truth.
* `reads_only_reports`: two worlds with the same reports recognise the same events.
* `admits_univ`: when every attester is authorised and the report is on time, recognition is the
  quorum rule `accept` of Stage 532.

Built on earlier stages: the rule extends Stage 532 (`admits_univ`) with an authorised set and a
filing window. `quorum_truth_428` is Stage 428's `quorum_truth` for certified figures, and
`certified_not_true_428` is Stage 428's `certified_not_true`. `honest_quorum_true` and
`false_recognised` are the same two facts for the dated rule here.

**Not claimed here.** That the authorised set is honest, or that `f < k` holds for any real set of
attesters. Authentication of attesters.
-/

namespace EvidenceAdmission

open EscPrimitives

variable {A K : Type*}

/-- Authorised yes reports. -/
def authYes (auth : Finset A) (r : A → Bool) : ℕ := (auth.filter fun a => r a = true).card

/-- Admissible recognition of `e` from reports `r` filed at date `t`. -/
def Admits (auth : Finset A) (k w : ℕ) (r : A → Bool) (t : ℕ) (e : Event K) : Prop :=
  k ≤ authYes auth r ∧ e.time ≤ t ∧ t ≤ e.time + w

theorem admits_quorum {auth : Finset A} {k w t : ℕ} {r : A → Bool} {e : Event K}
    (h : Admits auth k w r t e) : k ≤ authYes auth r := h.1

theorem unauthorised_ignored {auth : Finset A} {k w t : ℕ} {r r' : A → Bool} {e : Event K}
    (hr : ∀ a ∈ auth, r a = r' a) : Admits auth k w r t e ↔ Admits auth k w r' t e := by
  have : authYes auth r = authYes auth r' := by
    unfold authYes; congr 1; exact Finset.filter_congr fun a ha => by rw [hr a ha]
  simp [Admits, this]

theorem early_rejected {auth : Finset A} {k w t : ℕ} {r : A → Bool} {e : Event K}
    (ht : t < e.time) : ¬ Admits auth k w r t e := fun h => absurd h.2.1 (not_le.2 ht)

theorem late_rejected {auth : Finset A} {k w t : ℕ} {r : A → Bool} {e : Event K}
    (ht : e.time + w < t) : ¬ Admits auth k w r t e := fun h => absurd h.2.2 (not_le.2 ht)

/-- If honest authorised attesters report the truth and fewer than `k` authorised attesters are
dishonest, recognition implies the event happened. -/
theorem honest_quorum_true {auth : Finset A} {k w t : ℕ} {r : A → Bool} {e : Event K}
    {happened : Prop} [Decidable happened] (honest : A → Prop) [DecidablePred honest]
    (htruth : ∀ a ∈ auth, honest a → r a = decide happened)
    (hfew : (auth.filter fun a => ¬ honest a).card < k) (h : Admits auth k w r t e) : happened := by
  by_contra hn
  have hsub : auth.filter (fun a => r a = true) ⊆ auth.filter fun a => ¬ honest a := by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, fun hh => ?_⟩
    have := htruth a ha.1 hh
    rw [ha.2] at this
    simp [hn] at this
  have := Finset.card_le_card hsub
  exact absurd (lt_of_le_of_lt (le_trans h.1 this) hfew) (lt_irrefl _)

/-- Recognition is not truth: an on-time authorised quorum recognises any event. -/
theorem false_recognised {auth : Finset A} {k w t : ℕ} {r : A → Bool} {e : Event K}
    (hk : k ≤ authYes auth r) (h1 : e.time ≤ t) (h2 : t ≤ e.time + w) : Admits auth k w r t e :=
  ⟨hk, h1, h2⟩

theorem reads_only_reports {W : Type*} (report : W → A → Bool) {auth : Finset A} {k w t : ℕ}
    {e : Event K} {w₁ w₂ : W} (h : report w₁ = report w₂) :
    Admits auth k w (report w₁) t e ↔ Admits auth k w (report w₂) t e := by rw [h]

/-- With every attester authorised and an on-time report, recognition is Stage 532's rule. -/
theorem admits_univ [Fintype A] {k w t : ℕ} {r : A → Bool} {e : Event K} (h1 : e.time ≤ t)
    (h2 : t ≤ e.time + w) : Admits Finset.univ k w r t e ↔ EvidenceInterface.accept k r = true := by
  unfold Admits authYes EvidenceInterface.accept EvidenceInterface.yes
  simp only [h1, h2, and_true, decide_eq_true_eq]

/-- Stage 428: an honest-majority quorum certifies only true figures. -/
alias quorum_truth_428 := EvidenceGate.quorum_truth

/-- Stage 428: a dishonest quorum certifies a false figure. -/
alias certified_not_true_428 := EvidenceGate.certified_not_true

/-- Connect witness (Stage 1062): `honest_quorum_true` with one authorised
honest attester reporting `true`, quorum `k = 1`, event at time `5` admitted
at time `5`: the admitted event happened (`(1 : ℕ) = 1`). -/
theorem witness_honest_quorum_true : (1 : ℕ) = 1 := by
  exact honest_quorum_true (auth := {()}) (k := 1) (w := 10)
    (r := fun _ : Unit => true) (e := ⟨1, 5, ()⟩) (t := 5)
    (happened := (1 : ℕ) = 1) (fun _ => True)
    (fun a _ _ => by simp) (by simp) (by simp [Admits, authYes])

/-- Connect NEGATIVE (Stage 1062): dropping the named hypothesis `hfew`
(fewer dishonest authorised attesters than the quorum) in the same model
breaks `honest_quorum_true`: the single attester's `true` report admits the
event although it did not happen (`¬ (1 : ℕ) = 2`). -/
theorem honest_quorum_true_NEGATIVE :
    Admits ({()} : Finset Unit) 1 10 (fun _ : Unit => true) 5
        (⟨1, 5, ()⟩ : Event Unit) ∧ ¬ (1 : ℕ) = 2 := by
  exact ⟨by simp [Admits, authYes], by norm_num⟩

end EvidenceAdmission

#print axioms EvidenceAdmission.admits_quorum
#print axioms EvidenceAdmission.unauthorised_ignored
#print axioms EvidenceAdmission.early_rejected
#print axioms EvidenceAdmission.late_rejected
#print axioms EvidenceAdmission.honest_quorum_true
#print axioms EvidenceAdmission.false_recognised
#print axioms EvidenceAdmission.reads_only_reports
#print axioms EvidenceAdmission.admits_univ
#print axioms EvidenceAdmission.quorum_truth_428
#print axioms EvidenceAdmission.certified_not_true_428
#print axioms EvidenceAdmission.witness_honest_quorum_true
#print axioms EvidenceAdmission.honest_quorum_true_NEGATIVE
