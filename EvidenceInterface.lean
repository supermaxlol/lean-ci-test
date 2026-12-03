import Mathlib

/-! Stage 532 (draft): where outside facts enter.

Settlement never reads the world directly. It reads attestations: each of `n` attesters reports whether an event
happened, and the rule accepts the event when at least `k` report yes.

(i) `reads_only_reports`: two worlds with the same reports settle the same way. Settlement depends on reports, not on
    what happened; no proof here shows that an event happened.
(ii) `false_reports_settle`: if enough attesters report an event that did not happen, the rule accepts it. The
     software cannot detect this.
(iii) `honest_accepts`: if the event happened and at least `k` attesters report truthfully, it is accepted.
(iv) `few_liars_reject`: if the event did not happen and fewer than `k` attesters report falsely, it is rejected.
(v) `threshold_trade`: no threshold avoids both errors whatever the attesters do.

Limits: honesty of attesters is an assumption about people and institutions, not something proved. Legal, Shariah or
social legitimacy is outside this model. See `EVIDENCE_MAPPING.md`. -/
noncomputable section
open scoped Classical

namespace EvidenceInterface

variable {A : Type*} [Fintype A]

/-- Number of yes reports. -/
def yes (r : A → Bool) : ℕ := (Finset.univ.filter fun a => r a = true).card

/-- Accept when at least `k` say yes. -/
def accept (k : ℕ) (r : A → Bool) : Bool := decide (k ≤ yes r)

/-- (i) Settlement is a function of the reports alone. -/
theorem reads_only_reports {W : Type*} (report : W → A → Bool) (k : ℕ) {w₁ w₂ : W}
    (h : report w₁ = report w₂) : accept k (report w₁) = accept k (report w₂) := by rw [h]

/-- (ii) Enough false reports are accepted. -/
theorem false_reports_settle {k : ℕ} {r : A → Bool} (h : k ≤ yes r) : accept k r = true := by
  simp [accept, h]

/-- Attester `a` is truthful about `truth`. -/
def Honest (truth : Bool) (r : A → Bool) (a : A) : Prop := r a = truth

/-- (iii) A true event with `k` truthful attesters is accepted. -/
theorem honest_accepts {k : ℕ} {r : A → Bool}
    (hk : k ≤ (Finset.univ.filter fun a => Honest true r a).card) : accept k r = true := by
  unfold Honest at hk
  have h' : k ≤ yes r := by unfold yes; convert hk
  exact decide_eq_true h'

/-- (iv) A false event with fewer than `k` false reports is rejected. -/
theorem few_liars_reject {k : ℕ} {r : A → Bool}
    (hk : (Finset.univ.filter fun a => ¬ Honest false r a).card < k) : accept k r = false := by
  have e : (Finset.univ.filter fun a => ¬ Honest false r a)
      = Finset.univ.filter fun a => r a = true := by
    ext a; simp [Honest]
  rw [e] at hk
  simp [accept, yes, not_le.2 hk]

/-- (v) With all reports yes the event is accepted whatever happened, and with none it is rejected. -/
theorem threshold_trade {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card A) :
    accept k (fun _ : A => true) = true ∧ accept k (fun _ : A => false) = false := by
  constructor
  · simp [accept, yes, hkn]
  · simp [accept, yes]; omega

end EvidenceInterface

end

#print axioms EvidenceInterface.reads_only_reports
#print axioms EvidenceInterface.false_reports_settle
#print axioms EvidenceInterface.honest_accepts
#print axioms EvidenceInterface.few_liars_reject
#print axioms EvidenceInterface.threshold_trade
