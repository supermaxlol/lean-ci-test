import CoalitionChallenge

/-! Stage 560 (draft): coalitions that share their gains.

Stage 553 shows that a group of attesters deviating from the truth leaves some member strictly worse off. A group could
try to fix that by side payments: members who gain pay those who lose. Here:

(i) `total_falls`: a deviation strictly lowers the group's total pay (each liar loses `R + S`, everyone else is unchanged).
(ii) `side_payments`: so for any transfers among the group that sum to zero, some member ends strictly worse off than
     under truthful reporting. No sharing rule rescues a joint lie.

Status: PROVED under stage 549's assumptions (the check sees the truth; every wrong outcome is challenged). Payments
from outside the group (a briber) are NOT covered: a briber who pays more than `R + S` per liar can buy a lie. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace SidePayments
open QuorumConsistency StakeSlash ChallengeRound CoalitionChallenge

variable {A : Type*} [Fintype A]

/-- (i) The group's total pay falls under any deviation. -/
theorem total_falls {R S g : ℝ} (hRS : -S < R) (k : ℕ) (θ : Bool) (r : A → Bool) (C : Finset A)
    (hC : ∀ a, r a ≠ θ → a ∈ C) (hr : r ≠ fun _ => θ) :
    ∑ a ∈ C, pay' R S g (fin k r θ) r a
      < ∑ a ∈ C, pay' R S g (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a := by
  obtain ⟨a0, ha0⟩ : ∃ a, r a ≠ θ := by
    by_contra h; push Not at h; exact hr (funext h)
  refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a0, hC a0 ha0, ?_⟩
  · rw [pay_own, pay_own, ite_eq_left rfl]
    split_ifs <;> linarith
  · rw [pay_own, pay_own, ite_eq_right ha0, ite_eq_left rfl]; linarith

/-- (ii) No zero-sum sharing rule makes a joint lie pay for everyone. -/
theorem side_payments {R S g : ℝ} (hRS : -S < R) (k : ℕ) (θ : Bool) (r : A → Bool) (C : Finset A)
    (hC : ∀ a, r a ≠ θ → a ∈ C) (hr : r ≠ fun _ => θ) (t : A → ℝ) (ht : ∑ a ∈ C, t a = 0) :
    ∃ a ∈ C, pay' R S g (fin k r θ) r a + t a
      < pay' R S g (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a := by
  by_contra h
  push Not at h
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ht, add_zero] at hs
  exact absurd hs (not_le.2 (total_falls hRS k θ r C hC hr))

end SidePayments

end

#print axioms SidePayments.total_falls
#print axioms SidePayments.side_payments
