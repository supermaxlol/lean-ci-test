import Mathlib

/-! Stage 529 (draft): a firm that fails, and who bears the loss.

A failed firm has assets `A ≥ 0`. Outside claims `c i ≥ 0` (wages, suppliers, protection) are paid first, pro rata
if assets fall short. What remains goes to owners by share. No owner owes more than they put in.

(i) `paid_sum`: everything is paid out; nothing is created or lost (`∑ claims paid + ∑ owners = A`).
(ii) `claims_first`: owners receive nothing unless claims are paid in full.
(iii) `pro_rata`: when assets fall short, every claim receives the same fraction.
(iv) `limited`: every payment is nonnegative, so no owner or claimant pays in.
(v) `loss_split`: claimants together lose exactly `max(0, C − A)`.
(vi) `continue_unanimous`: if carrying on is worth `V` to owners and `V ≥ A − C`, every owner weakly prefers
     continuing, by share.

Limits: priority among claims, renegotiation and the timing of recovery are not modelled. -/
noncomputable section
open scoped BigOperators

namespace Restructuring

variable {I O : Type*} [Fintype I] [Fintype O]

/-- Total claims. -/
def C (c : I → ℝ) : ℝ := ∑ i, c i

/-- Fraction of claims paid. -/
def frac (A : ℝ) (c : I → ℝ) : ℝ := if C c ≤ A then 1 else A / C c

/-- Payment to claim `i`. -/
def pay (A : ℝ) (c : I → ℝ) (i : I) : ℝ := frac A c * c i

/-- What is left for owners. -/
def rest (A : ℝ) (c : I → ℝ) : ℝ := max 0 (A - C c)

/-- Payment to owner `o` with shares `σ`. -/
def own (A : ℝ) (c : I → ℝ) (σ : O → ℝ) (o : O) : ℝ := σ o * rest A c

theorem C_nonneg {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) : 0 ≤ C c := Finset.sum_nonneg fun i _ => hc i

theorem paid_claims {A : ℝ} (hA : 0 ≤ A) {c : I → ℝ} (_hc : ∀ i, 0 ≤ c i) :
    ∑ i, pay A c i = min A (C c) := by
  unfold pay
  rw [← Finset.mul_sum]
  change frac A c * C c = _
  unfold frac
  by_cases h : C c ≤ A
  · simp only [h, ↓reduceIte, one_mul, min_eq_right h]
  · simp only [h, ↓reduceIte]
    push Not at h
    have hC : 0 < C c := lt_of_le_of_lt hA h
    rw [min_eq_left h.le]; field_simp

/-- (i) Everything is paid out. -/
theorem paid_sum {A : ℝ} (hA : 0 ≤ A) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : O → ℝ}
    (hσ : ∑ o, σ o = 1) : ∑ i, pay A c i + ∑ o, own A c σ o = A := by
  rw [paid_claims hA hc]
  unfold own
  rw [← Finset.sum_mul, hσ, one_mul]
  unfold rest
  rcases le_total A (C c) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

omit [Fintype O] in
/-- (ii) Owners receive nothing unless claims are paid in full. -/
theorem claims_first {A : ℝ} {c : I → ℝ} {σ : O → ℝ} (o : O) (h : A < C c) :
    own A c σ o = 0 := by
  unfold own rest; rw [max_eq_left (by linarith), mul_zero]

/-- (iii) Shortfalls are shared pro rata. -/
theorem pro_rata {A : ℝ} {c : I → ℝ} (h : A < C c) (i : I) : pay A c i = A / C c * c i := by
  unfold pay frac; simp only [not_le.2 h, ↓reduceIte]

omit [Fintype O] in
/-- (iv) Every payment is nonnegative. -/
theorem limited {A : ℝ} (hA : 0 ≤ A) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : O → ℝ}
    (hσ : ∀ o, 0 ≤ σ o) : (∀ i, 0 ≤ pay A c i) ∧ ∀ o, 0 ≤ own A c σ o := by
  refine ⟨fun i => mul_nonneg ?_ (hc i), fun o => mul_nonneg (hσ o) (le_max_left _ _)⟩
  unfold frac
  split_ifs
  · exact zero_le_one
  · exact div_nonneg hA (C_nonneg hc)

/-- (v) Claimants together lose exactly the shortfall. -/
theorem loss_split {A : ℝ} (hA : 0 ≤ A) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) :
    C c - ∑ i, pay A c i = max 0 (C c - A) := by
  rw [paid_claims hA hc]
  rcases le_total A (C c) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

omit [Fintype O] in
/-- (vi) Continuing is preferred by every owner when it is worth more than liquidation's remainder. -/
theorem continue_unanimous {A V : ℝ} {c : I → ℝ} {σ : O → ℝ} (hσ : ∀ o, 0 ≤ σ o)
    (hV : rest A c ≤ V) (o : O) : own A c σ o ≤ σ o * V :=
  mul_le_mul_of_nonneg_left hV (hσ o)

end Restructuring

end

#print axioms Restructuring.paid_sum
#print axioms Restructuring.claims_first
#print axioms Restructuring.pro_rata
#print axioms Restructuring.limited
#print axioms Restructuring.loss_split
#print axioms Restructuring.continue_unanimous
