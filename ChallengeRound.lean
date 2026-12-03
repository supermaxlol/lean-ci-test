import StakeSlash

/-! Stage 549 (draft): a challenge round against coordinated false reports.

Stages 541 and 547 show that paying attesters for agreeing with the outcome supports coordinated false reports, and
fails when one attester is pivotal. Here a challenger may dispute the outcome by posting a bond `D`; a check that
sees the truth `θ` (a court, a delayed oracle, an audit) then fixes the final outcome. Attesters are paid against the
final outcome.

(i) `final_true`: if a challenger disputes every wrong outcome, the final outcome is the truth.
(ii) `truth_dominant`: then reporting the truth is strictly better than lying for every attester, whatever the others
     report, when `−S < R` (the private gain no longer depends on reports).
(iii) `challenge_pays`: the challenger gains when a share `ρ` of the stakes slashed from `m` wrong reporters exceeds
      the bond plus the cost of the check.

Status: PROVED for this model. Everything rests on the check seeing the truth and on a challenger who watches and is
paid enough: if the check can be wrong or captured, or nobody challenges, the earlier results (541, 547) apply.
Groups of attesters are stage 553 (`CoalitionChallenge`). Who runs the check and why it is trusted is OUT OF
SCOPE (an institutional matter). -/
noncomputable section
open scoped Classical

namespace ChallengeRound
open QuorumConsistency StakeSlash

variable {A : Type*} [Fintype A]

/-- Final outcome: the truth if a challenge is made, else the attesters' outcome. -/
def final (k : ℕ) (r : A → Bool) (θ : Bool) (ch : Bool) : Bool := if ch then θ else acc k r

/-- Payment against the final outcome. -/
def pay' (R S g : ℝ) (fin : Bool) (r : A → Bool) (a : A) : ℝ :=
  (if r a = fin then R else -S) + (if fin = true then g else 0)

/-- (i) A challenger who disputes every wrong outcome makes the final outcome true. -/
theorem final_true (k : ℕ) (r : A → Bool) (θ : Bool) :
    final k r θ (decide (acc k r ≠ θ)) = θ := by
  unfold final
  by_cases h : acc k r = θ
  · simp [h]
  · simp [h]

/-- (ii) Truthful reporting strictly dominates. -/
theorem truth_dominant {R S g : ℝ} (hRS : -S < R) (k : ℕ) (θ : Bool) (r : A → Bool) (a : A) :
    pay' R S g (final k (Function.update r a (!θ)) θ (decide (acc k (Function.update r a (!θ)) ≠ θ)))
        (Function.update r a (!θ)) a
      < pay' R S g (final k (Function.update r a θ) θ (decide (acc k (Function.update r a θ) ≠ θ)))
        (Function.update r a θ) a := by
  rw [final_true, final_true]
  unfold pay'
  rw [Function.update_self, Function.update_self]
  cases θ <;> simp <;> linarith

/-- (iii) The challenger's net gain is positive when the slashed share covers bond and cost. -/
theorem challenge_pays {ρ S D c : ℝ} {m : ℕ} (h : D + c < ρ * S * m) : 0 < ρ * S * m - D - c := by
  linarith

end ChallengeRound

end

#print axioms ChallengeRound.final_true
#print axioms ChallengeRound.truth_dominant
#print axioms ChallengeRound.challenge_pays
