import QuorumConsistency

/-! Stage 541 (draft): paying attesters by stake and slash.

Stage 539 counts reports; it says nothing about why attesters report truthfully. Here each attester reports yes or
no, the event is accepted when at least `k` say yes, and an attester whose report agrees with the outcome is paid
`R`; one whose report disagrees loses stake `S`. Each attester may also gain `g` (of any sign) privately if the event
is accepted.

(i) `acc_update`: with `2 ≤ k ≤ n − 1`, when all other attesters give the same report, one attester cannot change
    the outcome.
(ii) `unanimous_best`: so when all others give the same report, giving that report too is a best response, whatever
     the private gain `g`, as long as `−S ≤ R`.
(iii) `truthful_equilibrium`: everyone reporting the truth is an equilibrium (no single attester gains by deviating).
(iv) `collusive_equilibrium`: everyone reporting the opposite of the truth is also an equilibrium.

Status: PROVED for one-shot reports with a single deviator. Point (iv) is the limit: the payments reward agreement
with the outcome, not truth, since the truth is not observed. Truth is one equilibrium among others. Stopping
coordinated false reports needs something outside this game (an outside check on outcomes, challenge rounds,
independence of attesters). Stage 549 (`ChallengeRound`) adds a challenge round with an outside check; stage 547
(`PivotalAttester`) treats pivotal attesters. Groups of deviators are not covered. -/
noncomputable section
open scoped Classical

namespace StakeSlash
open QuorumConsistency

variable {A : Type*} [Fintype A]

/-- Accepted when at least `k` say yes. -/
def acc (k : ℕ) (r : A → Bool) : Bool := decide (k ≤ (Y r).card)

/-- An attester's payoff: `R` for agreeing with the outcome, `−S` otherwise, plus private gain `g` if accepted. -/
def pay (R S g : ℝ) (k : ℕ) (r : A → Bool) (a : A) : ℝ :=
  (if r a = acc k r then R else -S) + (if acc k r = true then g else 0)

/-- (i) One attester cannot move a unanimous outcome when `2 ≤ k ≤ n − 1`. -/
theorem acc_update {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card A) (v b : Bool) (a : A) :
    acc k (Function.update (fun _ => v) a b) = v := by
  cases v
  · have hsub : Y (Function.update (fun _ => false) a b) ⊆ {a} := by
      intro x hx
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_singleton]
      by_contra hxa
      rw [Function.update_of_ne hxa] at hx
      exact Bool.false_ne_true hx
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    unfold acc
    rw [decide_eq_false_iff_not]
    omega
  · have hsub : Finset.univ.erase a ⊆ Y (Function.update (fun _ => true) a b) := by
      intro x hx
      simp [Y, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at this
    unfold acc
    rw [decide_eq_true_iff]
    omega

/-- (ii) Matching a unanimous report is a best response. -/
theorem unanimous_best {R S g : ℝ} (hRS : -S ≤ R) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k + 1 ≤ Fintype.card A) (v b : Bool) (a : A) :
    pay R S g k (Function.update (fun _ => v) a b) a ≤ pay R S g k (fun _ => v) a := by
  have h1 := acc_update hk2 hkn v b a
  have e : Function.update (fun _ : A => v) a v = fun _ => v := by
    ext x; by_cases hx : x = a <;> simp [hx]
  have h0 := acc_update hk2 hkn v v a
  rw [e] at h0
  unfold pay
  rw [h1, h0, Function.update_self]
  have hr : ((fun _ : A => v) a = v) := rfl
  rw [ite_eq_left hr]
  split_ifs <;> linarith

/-- (iii) Truthful reporting is an equilibrium. -/
theorem truthful_equilibrium {R S g : ℝ} (hRS : -S ≤ R) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k + 1 ≤ Fintype.card A) (θ : Bool) :
    ∀ (a : A) b, pay R S g k (Function.update (fun _ : A => θ) a b) a ≤ pay R S g k (fun _ : A => θ) a :=
  fun a b => unanimous_best hRS hk2 hkn θ b a

/-- (iv) Reporting the opposite of the truth is also an equilibrium. -/
theorem collusive_equilibrium {R S g : ℝ} (hRS : -S ≤ R) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k + 1 ≤ Fintype.card A) (θ : Bool) :
    ∀ (a : A) b, pay R S g k (Function.update (fun _ : A => !θ) a b) a ≤ pay R S g k (fun _ : A => !θ) a :=
  fun a b => unanimous_best hRS hk2 hkn (!θ) b a

end StakeSlash

end

#print axioms StakeSlash.acc_update
#print axioms StakeSlash.unanimous_best
#print axioms StakeSlash.truthful_equilibrium
#print axioms StakeSlash.collusive_equilibrium
