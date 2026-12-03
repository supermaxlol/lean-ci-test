import StakeSlash

/-! Stage 547 (draft): attesters who decide the outcome.

Stage 541 covers attesters who cannot change the outcome alone. Here one attester is pivotal: the outcome follows
its report.

(i) `pivotal_diff`: a pivotal attester's payoff from saying yes minus saying no is exactly its private gain `g`.
    Reward and slash cancel: whatever it says, it agrees with the outcome.
(ii) `unanimity_pivotal`: under unanimity (`k = n`), when all others say yes, each attester is pivotal.
(iii) `truth_fails`: so under unanimity, if the truth is yes and an attester loses from acceptance (`g < 0`), reporting
      no is strictly better than reporting the truth: truthful reporting is not an equilibrium, for any `R`, `S`.

Status: PROVED. Stake and slash cannot discipline a pivotal attester, because payment follows the outcome its own
report decides. What would work is a check against something outside the reports; see stage 549. -/
noncomputable section
open scoped Classical

namespace PivotalAttester
open QuorumConsistency StakeSlash

variable {A : Type*} [Fintype A]

/-- (i) For a pivotal attester only the private gain matters. -/
theorem pivotal_diff {R S g : ℝ} {k : ℕ} {r : A → Bool} {a : A}
    (hp : ∀ b, acc k (Function.update r a b) = b) :
    pay R S g k (Function.update r a true) a - pay R S g k (Function.update r a false) a = g := by
  unfold pay
  rw [hp, hp, Function.update_self, Function.update_self]
  simp

/-- (ii) Under unanimity, each attester is pivotal when the others say yes. -/
theorem unanimity_pivotal (a : A) (b : Bool) :
    acc (Fintype.card A) (Function.update (fun _ => true) a b) = b := by
  cases b
  · have hsub : Y (Function.update (fun _ => true) a false) ⊆ Finset.univ.erase a := by
      intro x hx
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Finset.mem_erase.2 ⟨fun hxa => ?_, Finset.mem_univ _⟩
      subst hxa
      rw [Function.update_self] at hx
      exact Bool.false_ne_true hx
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at h1
    have h2 : 0 < Fintype.card A := Fintype.card_pos_iff.2 ⟨a⟩
    unfold acc
    rw [decide_eq_false_iff_not]
    omega
  · have e : Y (Function.update (fun _ : A => true) a true) = Finset.univ := by
      ext x
      simp [Y, Function.update_apply]
    unfold acc
    rw [decide_eq_true_iff, e, Finset.card_univ]

/-- (iii) Under unanimity, truthful reporting is not an equilibrium for an attester with `g < 0`. -/
theorem truth_fails {R S g : ℝ} (hg : g < 0) (a : A) :
    pay R S g (Fintype.card A) (fun _ => true) a
      < pay R S g (Fintype.card A) (Function.update (fun _ => true) a false) a := by
  have e : Function.update (fun _ : A => true) a true = fun _ => true := by
    ext x; by_cases hx : x = a <;> simp [hx]
  have h := pivotal_diff (R := R) (S := S) (g := g) (r := fun _ : A => true) (a := a)
    (unanimity_pivotal a)
  rw [e] at h
  linarith

end PivotalAttester

end

#print axioms PivotalAttester.pivotal_diff
#print axioms PivotalAttester.unanimity_pivotal
#print axioms PivotalAttester.truth_fails
